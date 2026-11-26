import MaxwellND.RegularityDifference

/-! # Bootstrap of the physical electric and magnetic Fourier graphs -/

noncomputable section
namespace MaxwellND.Cell

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000

variable {n : ℕ} {ι : Type*} [Fintype ι]

protected theorem CellH1.add {u v : Coefficients n ι} (hu : CellH1 u) (hv : CellH1 v) :
    CellH1 (u+v) := by
  apply cellH1_of_diff_bound
  intro j
  obtain ⟨B,hB,hB'⟩ := cellH1_diff_bound hu j
  obtain ⟨C,hC,hC'⟩ := cellH1_diff_bound hv j
  refine ⟨B+C, add_nonneg hB hC, fun t ht => ?_⟩
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (hB' t ht) (hC' t ht))

protected theorem CellH1.smul {u : Coefficients n ι} (hu : CellH1 u) (a : ℂ) :
    CellH1 (a • u) := by
  apply cellH1_of_diff_bound
  intro j
  obtain ⟨B,hB,hB'⟩ := cellH1_diff_bound hu j
  refine ⟨‖a‖*B, mul_nonneg (norm_nonneg _) hB, fun t ht => ?_⟩
  rw [map_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (hB' t ht) (norm_nonneg _)

theorem cellH1_zero : CellH1 (0 : Coefficients n ι) :=
  cellH1_of_diff_bound _ (fun _ => ⟨0, le_rfl, fun _ _ => by simp⟩)

theorem cellDerivative_add {u v : Coefficients n ι}
    (hu : CellH1 u) (hv : CellH1 v) (j : Fin n) :
    cellDerivative (hu.add hv) j = cellDerivative hu j + cellDerivative hv j := by
  apply lp.ext
  funext m
  simp only [cellDerivative_apply, lp.coeFn_add, Pi.add_apply, smul_add]

theorem cellDerivative_smul {u : Coefficients n ι} (hu : CellH1 u) (a : ℂ) (j : Fin n) :
    cellDerivative (hu.smul a) j = a • cellDerivative hu j := by
  apply lp.ext
  funext m
  simp only [cellDerivative_apply, lp.coeFn_smul, Pi.smul_apply]
  exact smul_comm _ _ _

theorem cellDerivative_zero (j : Fin n) :
    cellDerivative (cellH1_zero (ι := ι)) j = 0 := by
  apply lp.ext
  funext m
  change cellDerivativeSymbol j m • (0 : EuclideanSpace ℂ ι) = 0
  exact smul_zero _

theorem Exterior.cellDerivative {k : Symbol.Wavevector n} {u : Electric n} {b : Magnetic n}
    (h : Exterior k u b) (hu : CellH1 u) (hb : CellH1 b) (j : Fin n) :
    Exterior k (cellDerivative hu j) (cellDerivative hb j) := by
  intro m
  rw [cellDerivative_apply, cellDerivative_apply, map_smul, h m]

theorem Codifferential.cellDerivative {k : Symbol.Wavevector n} {b : Magnetic n} {u : Electric n}
    (h : Codifferential k b u) (hb : CellH1 b) (hu : CellH1 u) (j : Fin n) :
    Codifferential k (cellDerivative hb j) (cellDerivative hu j) := by
  intro m
  rw [cellDerivative_apply, cellDerivative_apply, map_smul, h m]

theorem Closed.cellDerivative {k : Symbol.Wavevector n} {b : Magnetic n}
    (h : Closed k b) (hb : CellH1 b) (j : Fin n) : Closed k (MaxwellND.Cell.cellDerivative hb j) := by
  intro m
  obtain ⟨ha,hc⟩ := h m
  let α := cellDerivativeSymbol j m
  have he (r s : Fin n) : MaxwellND.Cell.cellDerivative hb j m (r,s) = α * b m (r,s) := rfl
  have halt : Alternating (MaxwellND.Cell.cellDerivative hb j m) := by
    intro r s
    rw [he, he, ha r s, mul_neg]
  refine ⟨halt, fun r s t => ?_⟩
  let q := wave k m
  have hc' := hc r s t
  change Complex.I * (Symbol.component q r * b m (s,t) - Symbol.component q s * b m (r,t) +
      Symbol.component q t * b m (r,s)) = 0 at hc'
  change Complex.I * (Symbol.component q r * MaxwellND.Cell.cellDerivative hb j m (s,t) -
      Symbol.component q s * MaxwellND.Cell.cellDerivative hb j m (r,t) +
      Symbol.component q t * MaxwellND.Cell.cellDerivative hb j m (r,s)) = 0
  rw [he, he, he]
  linear_combination α * hc'

/-- One weak derivative is a strong limit of translations on the domain
established by the Fourier moment, allowing actual product differentiation. -/
theorem tendsto_cellDifference_cellDerivative {u : Coefficients n ι} (hu : CellH1 u)
    (j : Fin n) :
    Tendsto (fun t => cellDifference j t u) (𝓝[≠] (0 : ℝ)) (𝓝 (cellDerivative hu j)) := by
  let v := cellDerivative hu j
  let δ (t : ℝ) := cellDifference j t u - v
  have hsum : Tendsto (fun t => ∑' m : Lattice n, ‖δ t m‖^2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hdom : Summable (fun m : Lattice n => (6*Real.pi)^2 * ((m j : ℝ)^2 * ‖u m‖^2)) :=
      (hu j).mul_left _
    have hmode (m : Lattice n) : Tendsto (fun t => ‖δ t m‖^2) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hlim := ((tendsto_cellDifferenceSymbol j m).smul (tendsto_const_nhds (x := u m))).sub
        (tendsto_const_nhds (x := v m))
      simpa only [δ, lp.coeFn_sub, Pi.sub_apply, cellDifference_apply, v, cellDerivative_apply,
        sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hlim.norm.pow 2
    have hbound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ m : Lattice n,
        ‖‖δ t m‖^2‖ ≤ (6*Real.pi)^2 * ((m j : ℝ)^2 * ‖u m‖^2) := by
      filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with t ht m
      have ht' : t ≠ 0 := ht
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (m j : ℝ), ← mul_pow, ← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      change ‖cellDifference j t u m-v m‖ ≤ _
      calc
        _ ≤ ‖cellDifference j t u m‖ + ‖v m‖ := norm_sub_le _ _
        _ ≤ (4*Real.pi*|(m j : ℝ)|)*‖u m‖ + (2*Real.pi*|(m j : ℝ)|)*‖u m‖ := by
          rw [cellDifference_apply, norm_smul, show v m = _ from cellDerivative_apply hu j m, norm_smul]
          refine add_le_add (mul_le_mul_of_nonneg_right (norm_cellDifferenceSymbol_le j ht' m)
            (norm_nonneg _)) ?_
          simp [cellDerivativeSymbol, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg Real.pi_pos.le, mul_assoc]
        _ = _ := by ring
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hdom hmode hbound
  have hs (u : Coefficients n ι) : HasSum (fun m => ‖u m‖^2) (‖u‖^2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) u
  have hlim : Tendsto (fun t => ‖δ t‖^2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [(hs _).tsum_eq] using hsum
  have hnorm : Tendsto (fun t => Real.sqrt (‖δ t‖^2)) (𝓝[≠] (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  have hzero : Tendsto δ (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hnorm)
  simpa only [δ, sub_add_cancel, zero_add] using hzero.add (tendsto_const_nhds (x := v))

/-- Integral Sobolev orders on the Fourier cell, including mixed derivatives. -/
def CellSobolev : ℕ → Coefficients n ι → Prop
  | 0, _ => True
  | r+1, u => ∃ h : CellH1 u, ∀ j, CellSobolev r (cellDerivative h j)

theorem CellSobolev.add {r : ℕ} {u v : Coefficients n ι} (hu : CellSobolev r u)
    (hv : CellSobolev r v) : CellSobolev r (u+v) := by
  induction r generalizing u v with
  | zero => trivial
  | succ r ih =>
    obtain ⟨h₁,hu⟩ := hu
    obtain ⟨h₂,hv⟩ := hv
    exact ⟨h₁.add h₂, fun j => (cellDerivative_add h₁ h₂ j).symm ▸ ih (hu j) (hv j)⟩

theorem CellSobolev.lower {r : ℕ} {u : Coefficients n ι} (hu : CellSobolev (r+1) u) :
    CellSobolev r u := by
  induction r generalizing u with
  | zero => trivial
  | succ r ih =>
    obtain ⟨h,hd⟩ := hu
    exact ⟨h, fun j => ih (hd j)⟩

theorem cellSobolev_zero (r : ℕ) : CellSobolev r (0 : Coefficients n ι) := by
  induction r with
  | zero => trivial
  | succ r ih =>
    refine ⟨cellH1_zero, fun j => ?_⟩
    rwa [cellDerivative_zero]

/-- A family of material multipliers is closed under weak differentiation. -/
def CellProductRule (M : Set (Electric n →L[ℂ] Electric n)) : Prop :=
  ∀ A ∈ M, ∃ B : Fin n → Electric n →L[ℂ] Electric n, (∀ j, B j ∈ M) ∧
    ∀ (u : Electric n) (hu : CellH1 u), ∃ hAu : CellH1 (A u), ∀ j,
      cellDerivative hAu j = A (cellDerivative hu j) + B j u

theorem CellSobolev.map_of_productRule {M : Set (Electric n →L[ℂ] Electric n)}
    (hM : CellProductRule M) {A : Electric n →L[ℂ] Electric n} (hA : A ∈ M) {r : ℕ}
    {u : Electric n} (hu : CellSobolev r u) : CellSobolev r (A u) := by
  induction r generalizing A u with
  | zero => trivial
  | succ r ih =>
    obtain ⟨B,hB,hprod⟩ := hM A hA
    have hlow := hu.lower
    obtain ⟨h,hd⟩ := hu
    obtain ⟨hAu,hder⟩ := hprod u h
    refine ⟨hAu, fun j => ?_⟩
    rw [hder]
    exact (ih hA (hd j)).add (ih (hB j) hlow)

/-- Bootstrapping the two genuine weak graphs uses closedness of the magnetic
field and the first electric constitutive estimate at each step. -/
theorem cellSobolev_of_closed_system {k : Symbol.Wavevector n}
    {M : Set (Electric n →L[ℂ] Electric n)} (hM : CellProductRule M)
    {A : Electric n →L[ℂ] Electric n} (hA : A ∈ M) {m K : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (hpos : ∀ u, m*‖u‖^2 ≤ (inner ℂ u (A u)).re)
    (hcomm : ∀ (j : Fin n) (t : ℝ), t ≠ 0 → ∀ u : Electric n,
      ‖cellDifference j t (A u) - A (cellDifference j t u)‖ ≤ K*‖u‖)
    (r : ℕ) {z : ℂ} {B G : Magnetic n} {E F : Electric n}
    (hB : Closed k B) (hD : Codifferential k B (A E+F)) (hE : Exterior k E (z • B+G))
    (hF : CellSobolev r F) (hG : CellSobolev r G) : CellSobolev r B ∧ CellSobolev r E := by
  induction r generalizing B E F G with
  | zero => exact ⟨trivial, trivial⟩
  | succ r ih =>
    obtain ⟨_,lowE⟩ := ih hB hD hE hF.lower hG.lower
    obtain ⟨dA,hdA,hprod⟩ := hM A hA
    obtain ⟨f₁,df⟩ := hF
    obtain ⟨g₁,dg⟩ := hG
    have b₁ := magnetic_H1_of_closed hB hD
    have e₁ := electric_H1_of_constitutive_source A hm hK hpos hcomm
      (fun q => (hB q).choose) hD hE f₁
    obtain ⟨a₁,da⟩ := hprod E e₁
    have hd (j : Fin n) : CellSobolev r (cellDerivative b₁ j) ∧
        CellSobolev r (cellDerivative e₁ j) := by
      have hdD := hD.cellDerivative b₁ (a₁.add f₁) j
      have hdE := hE.cellDerivative e₁ ((b₁.smul z).add g₁) j
      rw [cellDerivative_add a₁ f₁ j, da j, add_assoc] at hdD
      rw [cellDerivative_add (b₁.smul z) g₁ j, cellDerivative_smul b₁ z j] at hdE
      exact ih (hB.cellDerivative b₁ j) hdD hdE
        ((lowE.map_of_productRule hM (hdA j)).add (df j)) (dg j)
    exact ⟨⟨b₁, fun j => (hd j).1⟩, ⟨e₁, fun j => (hd j).2⟩⟩

theorem CellSobolev.coordinate_moment {r : ℕ} {u : Coefficients n ι}
    (hu : CellSobolev r u) (j : Fin n) :
    Summable (fun m : Lattice n => (m j : ℝ)^(2*r) * ‖u m‖^2) := by
  induction r generalizing u with
  | zero => simpa using (lp.hasSum_norm (p := 2) (by norm_num) u).summable
  | succ r ih =>
    obtain ⟨h,hd⟩ := hu
    have hπ : (2*Real.pi)^2 ≠ 0 := by positivity
    have hsum := (ih (hd j)).mul_left ((2*Real.pi)^2)⁻¹
    apply hsum.congr
    intro m
    rw [cellDerivative_apply, norm_smul, mul_pow ‖cellDerivativeSymbol j m‖ ‖u m‖]
    have hn : ‖cellDerivativeSymbol j m‖^2 = (2*Real.pi)^2 * (m j : ℝ)^2 := by
      simp [cellDerivativeSymbol, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hn, show 2*(r+1) = 2*r+2 by omega, pow_add]
    field_simp

end MaxwellND.Cell
