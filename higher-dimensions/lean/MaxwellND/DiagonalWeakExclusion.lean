import MaxwellND.CellMass
import MaxwellND.Dilation
import MaxwellND.RegularitySmoothMaterial
import MaxwellND.SmoothFourierSeries

/-! Exact passage from a weak Fourier cell pair with smooth electric representative
to the physical diagonal electric equation. -/

noncomputable section
namespace MaxwellND.Cell

open MeasureTheory MaxwellND.Smooth
open scoped ContDiff BoundedContinuousFunction

variable {n : ℕ}

local instance diagonalWeakCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance diagonalWeakCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- A smooth periodic representative of the Fourier electric field. -/
def HasSmoothPeriodicRepresentative (E : Electric n) : Prop :=
  ∃ (U : Fin n → Space n → ℂ) (hp : ∀ i, Floquet.Periodic 1 (U i))
    (hs : ∀ i, ContDiff ℝ ∞ (U i)),
    physicalCoefficients hp (fun i => (hs i).continuous) = E

private theorem diagonal_product_periodic (lam : Physical.Diagonal n)
    {U : Fin n → Space n → ℂ} (hp : ∀ i, Physical.LatticePeriodic 1 (lam i))
    (hpU : ∀ i, Floquet.Periodic 1 (U i)) (i : Fin n) :
    Floquet.Periodic 1 (fun x => (lam i x : ℂ) * U i x) := by
  intro p x
  change (lam i (x + Floquet.latticeVector 1 p) : ℂ) * U i (x + Floquet.latticeVector 1 p) =
    (lam i x : ℂ) * U i x
  have hphase : (lam i (x + Floquet.latticeVector 1 p) : ℂ) = (lam i x : ℂ) :=
    (real_periodic_complex (hp i)) p x
  rw [hphase, hpU i p x]

private theorem diagonal_physicalCoefficients_mul (lam : Physical.Diagonal n)
    (hlam : ∀ i, Continuous (lam i)) (hp : ∀ i, Physical.LatticePeriodic 1 (lam i))
    {U : Fin n → Space n → ℂ}
    (hpU : ∀ i, Floquet.Periodic 1 (U i)) (hcU : ∀ i, Continuous (U i)) :
    physicalCoefficients (F := fun i x => (lam i x : ℂ) * U i x)
      (diagonal_product_periodic lam hp hpU)
      (fun i => (Complex.continuous_ofReal.comp (hlam i)).mul (hcU i)) =
      slowMaterial lam hlam hp (physicalCoefficients hpU hcU) := by
  let a (i : Fin n) := realOnCell (hp i) (hlam i)
  let g := profilesOnCell hpU hcU
  let f := profilesOnCell (F := fun i x => (lam i x : ℂ) * U i x)
    (diagonal_product_periodic lam hp hpU)
    (fun i => (Complex.continuous_ofReal.comp (hlam i)).mul (hcU i))
  let hA (i : Fin n) := (realOnCell_aeBound (hp i) (hlam i)).mono fun q h => h.trans <|
    Finset.single_le_sum (f := fun j => ‖a j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  apply (cellFourier n (Fin n)).injective
  change cellFourier n (Fin n) (continuousCoefficients f) =
    cellFourier n (Fin n)
      (diagonalMaterial (fun i => a i) (fun i => (a i).continuous.aemeasurable) hA
        (continuousCoefficients g))
  apply Lp.ext
  filter_upwards [continuousCoefficients_ae f, continuousCoefficients_ae g,
    diagonalMaterial_ae (fun i => a i) (fun i => (a i).continuous.aemeasurable) hA
      (continuousCoefficients g)] with q hf hg hmat
  rw [hf]
  apply PiLp.ext
  intro i
  rw [hmat i, hg]
  obtain ⟨x, rfl⟩ := cellProjection_surjective (d := n) (show (1 : ℝ) ≠ 0 by norm_num) q
  change f i (cellProjection 1 x) = (a i (cellProjection 1 x) : ℂ) * g i (cellProjection 1 x)
  simp only [a, f, g, profilesOnCell, realOnCell_projection, descendCell_projection]

private theorem covD_smooth (k : Space n) (i : Fin n) {u : Space n → ℂ}
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (Floquet.covD k i u) :=
  (((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).add
    (contDiff_const.mul hu))

private def gaugeSmooth (k : Space n) (U : Fin n → Space n → ℂ)
    (hs : ∀ i, ContDiff ℝ ∞ (U i)) (i : Fin n) : A n :=
  ⟨Floquet.gauge k (U i), (Smooth.contDiff_phase k).mul (hs i)⟩

private theorem gaugeSmooth_mem (k : Space n) (U : Fin n → Space n → ℂ)
    (hp : ∀ i, Floquet.Periodic 1 (U i)) (hs : ∀ i, ContDiff ℝ ∞ (U i)) (i : Fin n) :
    gaugeSmooth k U hs i ∈ blochSpace 1 (axialCharacter k) := by
  intro j x
  have hf := (Floquet.quasiperiodic_gauge_iff 1 k (U i)).mpr (hp i) (Pi.single j 1) x
  have hlat : Floquet.latticeVector 1 (Pi.single j 1) = (1 : ℝ) • dir j :=
    latticeVector_axis 1 j
  rw [hlat] at hf
  have hchar : Floquet.phase k ((1 : ℝ) • dir j) = axialCharacter k j := calc
    _ = coordinateCharacter 1 k j := by rw [← hlat]; rfl
    _ = _ := by rw [coordinateCharacter_eq]; simp [axialCharacter]
  rw [hchar] at hf
  simpa only [gaugeSmooth] using hf

private theorem gaugeSmooth_electricOperator (k : Space n) (U : Fin n → Space n → ℂ)
    (hs : ∀ i, ContDiff ℝ ∞ (U i)) (i : Fin n) (x : Space n) :
    (electricOperator (calculus n) (gaugeSmooth k U hs) i).val x =
      Floquet.phase k x *
        (-(∑ j, Floquet.covD k j (Floquet.covD k j (U i) - Floquet.covD k i (U j)) x)) := by
  let V (j l : Fin n) := Floquet.covD k j (U l) - Floquet.covD k l (U j)
  have hV (j l : Fin n) : ContDiff ℝ ∞ (V j l) :=
    (covD_smooth k j (hs l)).sub (covD_smooth k l (hs j))
  have hfirst (j l : Fin n) :
      (exteriorOne (calculus n) (gaugeSmooth k U hs) j l).val = Floquet.gauge k (V j l) := by
    change Floquet.partialD j (Floquet.gauge k (U l)) -
      Floquet.partialD l (Floquet.gauge k (U j)) = _
    rw [Floquet.partialD_gauge k j ((hs l).differentiable (by simp)),
      Floquet.partialD_gauge k l ((hs j).differentiable (by simp))]
    funext y
    simp only [V, Floquet.gauge, Pi.sub_apply, mul_sub]
  have hval : (electricOperator (calculus n) (gaugeSmooth k U hs) i).val x =
      ∑ j, Floquet.partialD j ((exteriorOne (calculus n) (gaugeSmooth k U hs) i j).val) x := by
    let ev : A n →ₗ[ℝ] ℂ :=
      { toFun := fun u => u.val x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change ev (∑ j, partialDer j (exteriorOne (calculus n) (gaugeSmooth k U hs) i j)) = _
    rw [map_sum]
    rfl
  rw [hval]
  have hterm (j : Fin n) :
      Floquet.partialD j (Floquet.gauge k (V i j)) x =
        -(Floquet.phase k x * Floquet.covD k j (V j i) x) := by
    rw [Floquet.partialD_gauge k j ((hV i j).differentiable (by simp))]
    have hneg : V i j = -(V j i) := by unfold V; abel
    rw [hneg]
    unfold Floquet.gauge Floquet.covD Floquet.partialD
    rw [fderiv_neg]
    simp only [ContinuousLinearMap.neg_apply, Pi.neg_apply]
    ring
  simp only [hfirst, hterm, ← Finset.mul_sum, ← Finset.sum_neg_distrib, ← mul_neg, V]

private theorem physicalCoefficients_eq_zero {U : Fin n → Space n → ℂ}
    (hp : ∀ i, Floquet.Periodic 1 (U i)) (hc : ∀ i, Continuous (U i))
    (hU : ∀ i x, U i x = 0) : physicalCoefficients hp hc = 0 := by
  have hvec : torusVector (profilesOnCell hp hc) = 0 := by
    ext q i
    obtain ⟨x, rfl⟩ := cellProjection_surjective (d := n) (show (1 : ℝ) ≠ 0 by norm_num) q
    change descendCell one_ne_zero (hp i) (hc i) (cellProjection 1 x) = 0
    rw [descendCell_projection]
    exact hU i x
  unfold physicalCoefficients continuousCoefficients
  rw [hvec, map_zero, map_zero]

/-- A continuous positive periodic diagonal has a common positive lower bound. -/
theorem exists_positive_diagonal_lower_bound (lam : Physical.Diagonal n)
    (hlam : ∀ i, Continuous (lam i)) (hp : ∀ i, Physical.LatticePeriodic 1 (lam i))
    (hpositive : ∀ i x, 0 < lam i x) :
    ∃ m : ℝ, 0 < m ∧ ∀ i x, m ≤ lam i x := by
  by_cases hn : n = 0
  · subst n
    exact ⟨1, zero_lt_one, fun i => Fin.elim0 i⟩
  letI : Nonempty (Fin n) := ⟨⟨0, Nat.zero_lt_of_ne_zero hn⟩⟩
  let a (p : Fin n × Torus n) : ℝ := realOnCell (hp p.1) (hlam p.1) p.2
  have ha : Continuous a := continuous_prod_of_discrete_left.mpr
    (fun i => (realOnCell (hp i) (hlam i)).continuous)
  obtain ⟨p, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty ha.continuousOn
  refine ⟨a p, ?_, ?_⟩
  · obtain ⟨i,q⟩ := p
    obtain ⟨x,rfl⟩ := cellProjection_surjective (d := n) (show (1 : ℝ) ≠ 0 by norm_num) q
    simpa only [a, realOnCell_projection] using hpositive i x
  · intro i x
    have h : a p ≤ a (i, cellProjection 1 x) := hmin (Set.mem_univ _)
    simpa only [a, realOnCell_projection] using h

/-- Positive smooth diagonal unit cells give smooth periodic representatives for
the electric component of every positive-energy weak pair. -/
theorem hasSmoothPeriodicRepresentative_of_smooth_diagonal_pair (lam : Physical.Diagonal n)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hp : ∀ i, Physical.LatticePeriodic 1 (lam i))
    (hpositive : ∀ i x, 0 < lam i x) {k : Symbol.Wavevector n} {z : ℝ} (hz : 0 < z)
    {B : Magnetic n} {E : Electric n}
    (hPair : Pair k (slowMaterial lam (fun i => (hs i).continuous) hp) z B E) :
    HasSmoothPeriodicRepresentative E := by
  obtain ⟨m, hm, hmin⟩ :=
    exists_positive_diagonal_lower_bound lam (fun i => (hs i).continuous) hp hpositive
  exact exists_smooth_periodic_coefficients E
    (fun r i => ((cellSobolev_of_smooth_diagonal_pair lam hp hs hm hmin hz.ne' hPair r).2).coordinate_moment i)

/-- Smooth diagonal cell exclusion rules out any weak Fourier pair whose electric
field has a smooth periodic representative. No separate magnetic regularity is needed. -/
theorem eq_zero_of_diagonalPair_of_smoothRepresentative (k : Space n)
    (lam : Physical.Diagonal n) (hlam : ∀ i, Continuous (lam i))
    (hp : ∀ i, Physical.LatticePeriodic 1 (lam i)) {z : ℝ} (hz : 0 < z)
    (hgap : ∀ (θ : Vector n ℝ) (F : Vector n (A n)),
      (∀ i, F i ∈ blochSpace 1 (axialCharacter θ)) →
      (∀ i x, (electricOperator (calculus n) F i).val x =
        ((z * lam i x : ℝ) : ℂ) * (F i).val x) → F = 0)
    {B : Magnetic n} {E : Electric n}
    (hPair : Pair k (slowMaterial lam hlam hp) z B E)
    (hRep : HasSmoothPeriodicRepresentative E) :
    B = 0 ∧ E = 0 := by
  obtain ⟨U, hpU, hsU, hU⟩ := hRep
  let V (i j : Fin n) := Floquet.covD k i (U j) - Floquet.covD k j (U i)
  have hpV (i j : Fin n) : Floquet.Periodic 1 (V i j) := fun p x => by
    simp only [V, Pi.sub_apply, ((hpU j).covD k i) p x, ((hpU i).covD k j) p x]
  have hsV (i j : Fin n) : ContDiff ℝ ∞ (V i j) :=
    (covD_smooth k i (hsU j)).sub (covD_smooth k j (hsU i))
  have hU₂ (i : Fin n) : ContDiff ℝ 2 (U i) :=
    (hsU i).of_le (WithTop.coe_le_coe.mpr le_top)
  have hV₂ (i j : Fin n) : ContDiff ℝ 2 (V i j) :=
    (hsV i j).of_le (WithTop.coe_le_coe.mpr le_top)
  let C₁ := physicalCoefficients (F := fun ij : Fin n × Fin n => V ij.1 ij.2)
    (fun ij => hpV ij.1 ij.2) (fun ij => (hsV ij.1 ij.2).continuous)
  have hC₁ : Exterior k E C₁ := by
    rw [← hU]
    exact Floquet.exterior_of_periodicCoefficients k hpU hU₂
  have hC₁z : C₁ = (z : ℂ) • B := by
    apply Subtype.ext
    funext m
    exact (hC₁ m).symm.trans (hPair.2 m)
  let R (i : Fin n) (x : Space n) := -∑ j, Floquet.covD k j (V j i) x
  have hpR : ∀ i, Floquet.Periodic 1 (R i) := periodic_flux k hpV hV₂
  have hcR : ∀ i, Continuous (R i) := continuous_flux k hV₂
  have hR : Codifferential k C₁ (physicalCoefficients hpR hcR) :=
    codifferential_of_physical k hpV hV₂
  have hRz : physicalCoefficients hpR hcR = (z : ℂ) • slowMaterial lam hlam hp E := by
    apply Subtype.ext
    funext m
    rw [← hR m, hC₁z, lp.coeFn_smul, Pi.smul_apply, map_smul, hPair.1 m]
    simp only [lp.coeFn_smul, Pi.smul_apply]
  let L (i : Fin n) (x : Space n) := (lam i x : ℂ) * U i x
  have hpL (i : Fin n) : Floquet.Periodic 1 (L i) := diagonal_product_periodic lam hp hpU i
  have hcL (i : Fin n) : Continuous (L i) :=
    (Complex.continuous_ofReal.comp (hlam i)).mul (hsU i).continuous
  have hL : physicalCoefficients hpL hcL = slowMaterial lam hlam hp E := by
    rw [← hU]
    exact diagonal_physicalCoefficients_mul lam hlam hp hpU (fun i => (hsU i).continuous)
  have hpZ (i : Fin n) : Floquet.Periodic 1 (fun x => (z : ℂ) * L i x) :=
    fun p x => congrArg ((z : ℂ) * ·) (hpL i p x)
  have hcZ (i : Fin n) : Continuous (fun x => (z : ℂ) * L i x) :=
    continuous_const.mul (hcL i)
  have hZ : physicalCoefficients hpZ hcZ = (z : ℂ) • slowMaterial lam hlam hp E := by
    rw [← hL]
    exact Floquet.periodicCoefficients_smul one_ne_zero (z : ℂ) hpL hcL
  have hpoint : R = fun i x => (z : ℂ) * L i x :=
    physicalCoefficients_injective hpR hcR hpZ hcZ (hRz.trans hZ.symm)
  let F := gaugeSmooth k U hsU
  have hF : F = 0 := by
    apply hgap k F (gaugeSmooth_mem k U hpU hsU)
    intro i x
    rw [gaugeSmooth_electricOperator]
    have h := congrFun (congrFun hpoint i) x
    change -(∑ j, Floquet.covD k j (V j i) x) = (z : ℂ) * ((lam i x : ℂ) * U i x) at h
    change Floquet.phase k x * (-(∑ j, Floquet.covD k j (V j i) x)) = _
    rw [h, Complex.ofReal_mul]
    change _ = ((z : ℂ) * (lam i x : ℂ)) * (Floquet.phase k x * U i x)
    ring
  have hU₀ (i : Fin n) (x : Space n) : U i x = 0 := by
    have h := congrArg (fun Y : Vector n (A n) => (Y i).val x) hF
    change Floquet.phase k x * U i x = 0 at h
    exact (mul_eq_zero.mp h).resolve_left (Floquet.phase_ne_zero k x)
  have hE₀ : E = 0 := hU.symm.trans (physicalCoefficients_eq_zero hpU (fun i => (hsU i).continuous) hU₀)
  have hzB : (z : ℂ) • B = 0 := by
    apply Subtype.ext
    funext m
    rw [← hPair.2 m, hE₀]
    change exteriorMode (wave k m) 0 = 0
    exact map_zero _
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  exact ⟨(smul_eq_zero.mp hzB).resolve_left hzC, hE₀⟩

end MaxwellND.Cell
