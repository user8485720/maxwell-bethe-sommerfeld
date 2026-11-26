import MaxwellND.Floquet

/-! Periodization intertwines the two differential operators on spatially compact
test forms, including multiplication by a periodic dielectric reciprocal. -/
noncomputable section
namespace MaxwellND.Floquet
open Set Filter
open scoped ContDiff
variable {n : ℕ}

theorem compactSupport_sum {ι : Type*} [Fintype ι] (f : ι → ScalarField n)
    (h : ∀ i, HasCompactSupport (f i)) : HasCompactSupport (∑ i, f i) := by
  classical
  have hs (s : Finset ι) : HasCompactSupport (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (HasCompactSupport.zero : HasCompactSupport (0 : ScalarField n))
    | insert i s hi hrec => rw [Finset.sum_insert hi]; exact (h i).add hrec
  exact hs Finset.univ

def exterior (E : Fin n → ScalarField n) (i j : Fin n) : ScalarField n :=
  partialD i (E j) - partialD j (E i)

def codifferential (B : Fin n → Fin n → ScalarField n) (l : Fin n) : ScalarField n :=
  -∑ j, partialD j (B j l)

theorem floquetSeries_sum {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 < T) (k : Space n)
    (f : ι → ScalarField n) (hc : ∀ i, HasCompactSupport (f i)) :
    floquetSeries T k (∑ i, f i) = ∑ i, floquetSeries T k (f i) := by
  funext x
  simp only [floquetSeries, Finset.sum_apply, Finset.mul_sum]
  exact Summable.tsum_finsetSum (fun i _ => summable_floquet_test hT k x (hc i))

theorem floquetSeries_neg (T : ℝ) (k : Space n) (f : ScalarField n) :
    floquetSeries T k (-f) = -floquetSeries T k f := by
  funext x
  simp [floquetSeries, tsum_neg]

theorem exterior_floquetSeries {T : ℝ} (hT : 0 < T) (k : Space n) (E : Fin n → ScalarField n)
    (hd : ∀ i, Differentiable ℝ (E i)) (hc : ∀ i, HasCompactSupport (E i)) (i j : Fin n) :
    exterior (fun s => floquetSeries T k (E s)) i j = floquetSeries T k (exterior E i j) := by
  have hs (i j : Fin n) : HasCompactSupport (partialD i (E j)) :=
    (hc j).fderiv_apply (𝕜 := ℝ) _
  rw [exterior, partialD_floquetSeries hT k (hd j) (hc j), partialD_floquetSeries hT k (hd i) (hc i),
    exterior, floquetSeries_sub hT k (hs i j) (hs j i)]

theorem codifferential_floquetSeries {T : ℝ} (hT : 0 < T) (k : Space n)
    (B : Fin n → Fin n → ScalarField n) (hd : ∀ i j, Differentiable ℝ (B i j))
    (hc : ∀ i j, HasCompactSupport (B i j)) (l : Fin n) :
    codifferential (fun i j => floquetSeries T k (B i j)) l =
      floquetSeries T k (codifferential B l) := by
  have hs (j : Fin n) : HasCompactSupport (partialD j (B j l)) :=
    (hc j l).fderiv_apply (𝕜 := ℝ) _
  simp only [codifferential, floquetSeries_neg, floquetSeries_sum hT k _ hs,
    partialD_floquetSeries hT k (hd _ _) (hc _ _)]

/-- Componentwise intertwining for the magnetic operator on smooth compact tests. -/
theorem magnetic_floquetSeries {T : ℝ} (hT : 0 < T) (k : Space n) {a : ScalarField n}
    (ha : Periodic T a) (hda : Differentiable ℝ a) (B : Fin n → Fin n → ScalarField n)
    (hB : ∀ i j, ContDiff ℝ 2 (B i j)) (hc : ∀ i j, HasCompactSupport (B i j)) (i j : Fin n) :
    exterior (fun l => a * codifferential (fun p q => floquetSeries T k (B p q)) l) i j =
      floquetSeries T k (exterior (fun l => a * codifferential B l) i j) := by
  have hD (p q : Fin n) : Differentiable ℝ (partialD p (B p q)) := by
    have h : ContDiff ℝ 1 (partialD p (B p q)) :=
      ((hB p q).contDiff_fderiv_apply (m := 1) (by norm_num)).comp
        (contDiff_id.prodMk contDiff_const)
    exact h.differentiable (by norm_num)
  have hcd (l : Fin n) : Differentiable ℝ (codifferential B l) :=
    (Differentiable.sum fun p _ => hD p l).neg
  have hcs (l : Fin n) : HasCompactSupport (codifferential B l) :=
    (compactSupport_sum _ fun p => (hc p l).fderiv_apply (𝕜 := ℝ) (axisVector p)).neg
  have hB' (p q : Fin n) : Differentiable ℝ (B p q) := (hB p q).differentiable (by norm_num)
  simp_rw [codifferential_floquetSeries hT k B hB' hc,
    ← floquetSeries_periodic_mul T k ha]
  exact exterior_floquetSeries hT k _ (fun l => hda.mul (hcd l)) (fun l => (hcs l).mul_left) i j

end MaxwellND.Floquet
