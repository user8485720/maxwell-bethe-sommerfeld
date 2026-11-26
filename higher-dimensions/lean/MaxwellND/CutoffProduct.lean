import MaxwellND.Collar
import MaxwellND.CellProfiles

/-! Actual scalar multipliers and smooth cutoff product rules on Fourier graphs. -/
noncomputable section
namespace MaxwellND.Cell

set_option linter.unusedSectionVars false

open MeasureTheory Filter
open scoped Topology ContDiff BigOperators
local instance cutoffCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance cutoffCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem memLp_complexMul (a : Torus n → ℂ) (ha : AEMeasurable a volume) {M : ℝ}
    (hM : ∀ᵐ x ∂volume, ‖a x‖ ≤ M) (u : TorusField n ι) :
    MemLp (fun x => a x • u x) 2 volume :=
  (Lp.memLp u).of_le_mul (ha.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
    (hM.mono fun x hx => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private def complexMulLinear (a : Torus n → ℂ) (ha : AEMeasurable a volume) {M : ℝ}
    (hM : ∀ᵐ x ∂volume, ‖a x‖ ≤ M) : TorusField n ι →ₗ[ℂ] TorusField n ι where
  toFun u := (memLp_complexMul a ha hM u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add u v, (memLp_complexMul a ha hM (u + v)).coeFn_toLp,
      (memLp_complexMul a ha hM u).coeFn_toLp, (memLp_complexMul a ha hM v).coeFn_toLp,
      Lp.coeFn_add ((memLp_complexMul a ha hM u).toLp _) ((memLp_complexMul a ha hM v).toLp _)]
      with x huv hsum hu hv hadd
    simp only [hsum, hadd, huv, Pi.add_apply, hu, hv, smul_add]
  map_smul' z u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul z u, (memLp_complexMul a ha hM (z • u)).coeFn_toLp,
      (memLp_complexMul a ha hM u).coeFn_toLp, Lp.coeFn_smul z ((memLp_complexMul a ha hM u).toLp _)]
      with x hzu hprod hu hsmul
    simp only [RingHom.id_apply, hprod, hsmul, hzu, Pi.smul_apply, hu]
    exact smul_comm _ _ _

private def complexMulLp (a : Torus n → ℂ) (ha : AEMeasurable a volume) {M : ℝ}
    (hM : ∀ᵐ x ∂volume, ‖a x‖ ≤ M) : TorusField n ι →L[ℂ] TorusField n ι :=
  (complexMulLinear a ha hM).mkContinuous M fun u => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(memLp_complexMul a ha hM u).coeFn_toLp, hM] with x hu hx
    change ‖(memLp_complexMul a ha hM u).toLp _ x‖ ≤ M * ‖u x‖
    rw [hu, norm_smul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- Actual bounded complex scalar multiplication on Fourier-coefficient fields. -/
def complexFourierMultiplier (a : Torus n → ℂ) (ha : AEMeasurable a volume) {M : ℝ}
    (hM : ∀ᵐ x ∂volume, ‖a x‖ ≤ M) : Coefficients n ι →L[ℂ] Coefficients n ι :=
  let F := cellFourier n ι
  F.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((complexMulLp a ha hM).comp F.toLinearIsometry.toContinuousLinearMap)

theorem complexFourierMultiplier_ae (a : Torus n → ℂ) (ha : AEMeasurable a volume) {M : ℝ}
    (hM : ∀ᵐ x ∂volume, ‖a x‖ ≤ M) (u : Coefficients n ι) :
    ∀ᵐ x ∂volume, cellFourier n ι (complexFourierMultiplier a ha hM u) x =
      a x • cellFourier n ι u x := by
  let F := cellFourier n ι
  change ∀ᵐ x ∂volume, F (F.symm (complexMulLp a ha hM (F u))) x = a x • F u x
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (memLp_complexMul a ha hM (F u)).coeFn_toLp

/-- The continuous-mask realization is bounded by the supremum norm on the torus. -/
def continuousFourierMultiplier (a : C(Torus n, ℂ)) : Coefficients n ι →L[ℂ] Coefficients n ι :=
  complexFourierMultiplier a a.continuous.measurable.aemeasurable
    (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm a x)

theorem continuousFourierMultiplier_ae (a : C(Torus n, ℂ)) (u : Coefficients n ι) :
    ∀ᵐ x ∂volume, cellFourier n ι (continuousFourierMultiplier a u) x =
      a x • cellFourier n ι u x :=
  complexFourierMultiplier_ae _ _ _ _

def smoothComplexMultiplier {a : Space n → ℂ} (hp : Floquet.Periodic 1 a)
    (hc : Continuous a) : Coefficients n ι →L[ℂ] Coefficients n ι :=
  continuousFourierMultiplier (Smooth.descendCell one_ne_zero hp hc)

/-- A constant finite matrix acting pointwise on Fourier-synthesized fields. -/
def constantFourierMap (L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ) :
    Coefficients n ι →L[ℂ] Coefficients n κ :=
  (cellFourier n κ).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((L.compLpL 2 volume).comp (cellFourier n ι).toLinearIsometry.toContinuousLinearMap)

theorem constantFourierMap_ae (L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ)
    (u : Coefficients n ι) :
    ∀ᵐ x ∂volume, cellFourier n κ (constantFourierMap L u) x = L (cellFourier n ι u x) := by
  change ∀ᵐ x ∂volume, cellFourier n κ ((cellFourier n κ).symm
    (L.compLpL 2 volume (cellFourier n ι u))) x = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact L.coeFn_compLpL _

private theorem ae_sum_torusField {α : Type*} (s : Finset α) (u : α → TorusField n ι) :
    ∀ᵐ x ∂volume, (∑ i ∈ s, u i) x = ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero (E := EuclideanSpace ℂ ι) (p := 2) (μ := (volume : Measure (Torus n)))]
      with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (u i) (∑ j ∈ s, u j), ih] with x hx h
    rw [hx, Pi.add_apply, h]

/-- The ordered-coordinate wedge and negative contraction along one axis. -/
def wedgeAxis (i : Fin n) : ElectricMode n →L[ℂ] MagneticMode n :=
  (-Complex.I) • (exteriorMode (Pi.single i 1)).toContinuousLinearMap

def negContractAxis (i : Fin n) : MagneticMode n →L[ℂ] ElectricMode n :=
  (-Complex.I) • (codifferentialMode (Pi.single i 1)).toContinuousLinearMap

theorem wedgeAxis_apply (i : Fin n) (u : ElectricMode n) (j l : Fin n) :
    wedgeAxis i u (j,l) = (if j = i then u l else 0) - (if l = i then u j else 0) := by
  change -Complex.I * (Complex.I * (Symbol.component (Pi.single i 1) j * u l -
    Symbol.component (Pi.single i 1) l * u j)) = _
  rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  by_cases hj : j = i <;> by_cases hl : l = i <;> simp [Symbol.component, Pi.single_apply, hj, hl]

theorem negContractAxis_apply (i : Fin n) (u : MagneticMode n) (l : Fin n) :
    negContractAxis i u l = -u (i,l) := by
  change -Complex.I * (-Complex.I * ∑ j, Symbol.component (Pi.single i 1) j * u (j,l)) = _
  rw [← mul_assoc, neg_mul_neg, Complex.I_mul_I, neg_one_mul]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [Symbol.component]
  · intro j _ h
    simp [Symbol.component, h]
  · simp

/-- Descent of the covariant derivative of the cutoff, at the momentum difference. -/
def derivativeMask (t : Space n) {a : Space n → ℂ} (hp : Floquet.Periodic 1 a)
    (hc : ContDiff ℝ 2 a) (i : Fin n) : C(Torus n,ℂ) :=
  Smooth.descendCell one_ne_zero (hp.covD t i) (Smooth.contDiff_covD t i hc).continuous

def smoothExteriorCommutator (t : Space n) {a : Space n → ℂ} (hp : Floquet.Periodic 1 a)
    (hc : ContDiff ℝ 2 a) : Electric n →L[ℂ] Magnetic n :=
  ∑ i, (constantFourierMap (wedgeAxis i)).comp
    (continuousFourierMultiplier (derivativeMask t hp hc i))

def smoothCodifferentialCommutator (t : Space n) {a : Space n → ℂ} (hp : Floquet.Periodic 1 a)
    (hc : ContDiff ℝ 2 a) : Magnetic n →L[ℂ] Electric n :=
  ∑ i, (constantFourierMap (negContractAxis i)).comp
    (continuousFourierMultiplier (derivativeMask t hp hc i))

theorem smoothExteriorCommutator_ae (t : Space n) {a : Space n → ℂ}
    (hp : Floquet.Periodic 1 a) (hc : ContDiff ℝ 2 a) (E : Electric n) :
    ∀ᵐ x ∂volume, cellFourier n (Fin n × Fin n) (smoothExteriorCommutator t hp hc E) x =
      ∑ i, derivativeMask t hp hc i x • wedgeAxis i (cellFourier n (Fin n) E x) := by
  let U (i : Fin n) := continuousFourierMultiplier (derivativeMask t hp hc i) E
  let V (i : Fin n) := constantFourierMap (wedgeAxis i) (U i)
  simp only [smoothExteriorCommutator, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, map_sum]
  change ∀ᵐ x ∂volume, (∑ i, cellFourier n _ (V i)) x = _
  filter_upwards [ae_sum_torusField Finset.univ (fun i => cellFourier n _ (V i)),
    ae_all_iff.2 (fun i => constantFourierMap_ae (wedgeAxis i) (U i)),
    ae_all_iff.2 (fun i => continuousFourierMultiplier_ae (derivativeMask t hp hc i) E)]
    with x hs hv hu
  rw [hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show V i = constantFourierMap (wedgeAxis i) (U i) from rfl, hv i]
  rw [show U i = continuousFourierMultiplier (derivativeMask t hp hc i) E from rfl, hu i, map_smul]

theorem smoothCodifferentialCommutator_ae (t : Space n) {a : Space n → ℂ}
    (hp : Floquet.Periodic 1 a) (hc : ContDiff ℝ 2 a) (B : Magnetic n) :
    ∀ᵐ x ∂volume, cellFourier n (Fin n) (smoothCodifferentialCommutator t hp hc B) x =
      ∑ i, derivativeMask t hp hc i x • negContractAxis i (cellFourier n (Fin n × Fin n) B x) := by
  let U (i : Fin n) := continuousFourierMultiplier (derivativeMask t hp hc i) B
  let V (i : Fin n) := constantFourierMap (negContractAxis i) (U i)
  simp only [smoothCodifferentialCommutator, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, map_sum]
  change ∀ᵐ x ∂volume, (∑ i, cellFourier n _ (V i)) x = _
  filter_upwards [ae_sum_torusField Finset.univ (fun i => cellFourier n _ (V i)),
    ae_all_iff.2 (fun i => constantFourierMap_ae (negContractAxis i) (U i)),
    ae_all_iff.2 (fun i => continuousFourierMultiplier_ae (derivativeMask t hp hc i) B)]
    with x hs hv hu
  rw [hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show V i = constantFourierMap (negContractAxis i) (U i) from rfl, hv i]
  rw [show U i = continuousFourierMultiplier (derivativeMask t hp hc i) B from rfl, hu i, map_smul]

private def profileVector {U : ι → Space n → ℂ}
    (hp : ∀ i, Floquet.Periodic 1 (U i)) (hc : ∀ i, Continuous (U i)) :=
  torusVector (profilesOnCell hp hc)

@[simp] private theorem profileVector_projection {U : ι → Space n → ℂ}
    (hp : ∀ i, Floquet.Periodic 1 (U i)) (hc : ∀ i, Continuous (U i)) (x : Space n) (i : ι) :
    profileVector hp hc (Smooth.cellProjection 1 x) i = U i x := by
  change Smooth.descendCell one_ne_zero (hp i) (hc i) (Smooth.cellProjection 1 x) = _
  rw [Smooth.descendCell_projection]

private theorem physicalCoefficients_ae {U : ι → Space n → ℂ}
    (hp : ∀ i, Floquet.Periodic 1 (U i)) (hc : ∀ i, Continuous (U i)) :
    cellFourier n ι (physicalCoefficients hp hc) =ᵐ[volume] profileVector hp hc :=
  continuousCoefficients_ae _

private theorem physicalPhase_periodic (q : Lattice n) :
    Floquet.Periodic 1 (Physical.phase (Physical.planeMomentum 1 q)) :=
  Physical.plane_periodic one_ne_zero q

private theorem physicalPhase_smooth (q : Lattice n) :
    ContDiff ℝ ∞ (Physical.phase (Physical.planeMomentum 1 q)) := by
  simpa only [phase_eq] using Smooth.contDiff_phase (n := ∞) (Physical.planeMomentum 1 q)

private def planeProfile (q : Lattice n) (v : EuclideanSpace ℂ ι) (i : ι) (x : Space n) : ℂ :=
  Physical.phase (Physical.planeMomentum 1 q) x * v i

private theorem planeProfile_periodic (q : Lattice n) (v : EuclideanSpace ℂ ι) (i : ι) :
    Floquet.Periodic 1 (planeProfile q v i) :=
  fun m x => congrArg (fun z : ℂ => z * v i) (physicalPhase_periodic q m x)

private theorem planeProfile_smooth (q : Lattice n) (v : EuclideanSpace ℂ ι) (i : ι) :
    ContDiff ℝ ∞ (planeProfile q v i) := (physicalPhase_smooth q).mul contDiff_const

private theorem planeProfile_coefficients (q : Lattice n) (v : EuclideanSpace ℂ ι) :
    physicalCoefficients (planeProfile_periodic q v)
      (fun i => (planeProfile_smooth q v i).continuous) = lp.single 2 q v := by
  apply Subtype.ext
  funext m
  apply PiLp.ext
  intro j
  rw [physicalCoefficients_apply]
  let χ := UnitAddTorus.mFourier q
  have hχ (x : Space n) : χ (Smooth.cellProjection 1 x) =
      Physical.phase (Physical.planeMomentum 1 q) x := by
    have hmomentum : Smooth.wave (2*Real.pi/1) 0 q = Physical.planeMomentum 1 q := by
      funext i
      simp [Smooth.wave, Physical.planeMomentum]
    simpa only [χ, hmomentum, phase_eq] using Smooth.mFourier_cellProjection (d := n) 1 q x
  have hdesc : Smooth.descendCell one_ne_zero (planeProfile_periodic q v j)
      (planeProfile_smooth q v j).continuous = v j • χ := by
    ext z
    obtain ⟨x, rfl⟩ := Smooth.cellProjection_surjective (d := n) one_ne_zero z
    simp [hχ, planeProfile, mul_comm]
  unfold Smooth.cellCoefficient
  rw [hdesc, ← fourierAt_apply, map_smul]
  have hb : fourierAt m χ = (lp.single 2 q (1 : ℂ) : ScalarCoefficients n) m := by
    unfold fourierAt
    dsimp
    have he : χ.toLp 2 volume ℂ = UnitAddTorus.mFourierBasis (d := Fin n) q := by
      rw [show UnitAddTorus.mFourierBasis (d := Fin n) q = UnitAddTorus.mFourierLp 2 q from
        congrFun UnitAddTorus.coe_mFourierBasis q]
    rw [he]
    exact congrArg (fun u : ScalarCoefficients n => u m)
      ((UnitAddTorus.mFourierBasis (d := Fin n)).repr_self q)
  rw [hb]
  by_cases h : m = q
  · subst m
    simp
  · simp [h]

private theorem planeProfile_covD (k : Space n) (q : Lattice n) (v : EuclideanSpace ℂ ι)
    (i : ι) (j : Fin n) (x : Space n) :
    Floquet.covD k j (planeProfile q v i) x =
      (Complex.I * Symbol.component (wave k q) j) * planeProfile q v i x := by
  let p := Physical.planeMomentum 1 q
  have hd := (Floquet.hasFDerivAt_phase p x).mul_const (v i)
  unfold Floquet.covD Floquet.partialD
  change fderiv ℝ (fun y => Floquet.phase p y * v i) x (Floquet.axisVector j) +
    (Complex.I * (k j : ℂ)) * planeProfile q v i x = _
  rw [hd.fderiv]
  simp [ContinuousLinearMap.smul_apply, Floquet.exponent_axisVector, planeProfile, phase_eq,
    Symbol.component, wave, p, Physical.planeMomentum]
  ring

/-- Leibniz rule with a change of quasimomentum. -/
theorem covD_mul_sub (k k' : Space n) {a f : Space n → ℂ} (i : Fin n) (x : Space n)
    (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) :
    Floquet.covD k' i (fun y => a y * f y) x =
      a x * Floquet.covD k i f x + Floquet.covD (k'-k) i a x * f x := by
  unfold Floquet.covD Floquet.partialD
  have h := ha.hasFDerivAt.mul hf.hasFDerivAt
  rw [← show a * f = (fun y => a y * f y) from rfl, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Pi.sub_apply, Complex.ofReal_sub, Pi.mul_apply]
  ring

private theorem physical_coeff_covD (k : Space n) {f : Space n → ℂ}
    (hp : Floquet.Periodic 1 f) (hc : ContDiff ℝ 2 f) (i : Fin n) (m : Lattice n) :
    Smooth.cellCoefficient one_ne_zero (hp.covD k i) (Smooth.contDiff_covD k i hc).continuous m =
      (Complex.I * Symbol.component (wave k m) i) *
        Smooth.cellCoefficient one_ne_zero hp hc.continuous m := by
  simpa [Smooth.wave, Cell.wave, Symbol.component, add_comm] using
    Smooth.cellCoefficient_covD one_ne_zero hp hc k i m

private def exteriorProfile (k : Space n) (U : Fin n → Space n → ℂ)
    (ij : Fin n × Fin n) (x : Space n) :=
  Floquet.covD k ij.1 (U ij.2) x - Floquet.covD k ij.2 (U ij.1) x

private theorem exteriorProfile_periodic (k : Space n) {U : Fin n → Space n → ℂ}
    (hp : ∀ i, Floquet.Periodic 1 (U i)) (ij : Fin n × Fin n) :
    Floquet.Periodic 1 (exteriorProfile k U ij) := fun m x => by
  simp [exteriorProfile, (hp ij.2).covD k ij.1 m x, (hp ij.1).covD k ij.2 m x]

private theorem exteriorProfile_continuous (k : Space n) {U : Fin n → Space n → ℂ}
    (hc : ∀ i, ContDiff ℝ 2 (U i)) (ij : Fin n × Fin n) :
    Continuous (exteriorProfile k U ij) :=
  (Smooth.contDiff_covD k ij.1 (hc ij.2)).continuous.sub
    (Smooth.contDiff_covD k ij.2 (hc ij.1)).continuous

private theorem exterior_of_physical (k : Space n) {U : Fin n → Space n → ℂ}
    (hp : ∀ i, Floquet.Periodic 1 (U i)) (hc : ∀ i, ContDiff ℝ 2 (U i)) :
    Exterior k (physicalCoefficients hp (fun i => (hc i).continuous))
      (physicalCoefficients (exteriorProfile_periodic k hp) (exteriorProfile_continuous k hc)) := by
  intro m
  apply PiLp.ext
  rintro ⟨i,j⟩
  have he :
      Smooth.descendCell one_ne_zero (exteriorProfile_periodic k hp (i,j))
          (exteriorProfile_continuous k hc (i,j)) =
        Smooth.descendCell one_ne_zero ((hp j).covD k i)
          (Smooth.contDiff_covD k i (hc j)).continuous -
        Smooth.descendCell one_ne_zero ((hp i).covD k j)
          (Smooth.contDiff_covD k j (hc i)).continuous := by
    ext q
    obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective (d := n) one_ne_zero q
    simp [exteriorProfile]
  have hext : physicalCoefficients (exteriorProfile_periodic k hp)
      (exteriorProfile_continuous k hc) m (i,j) =
        (Complex.I * Symbol.component (wave k m) i) *
          Smooth.cellCoefficient one_ne_zero (hp j) (hc j).continuous m -
        (Complex.I * Symbol.component (wave k m) j) *
          Smooth.cellCoefficient one_ne_zero (hp i) (hc i).continuous m := by
    rw [physicalCoefficients_apply, Smooth.cellCoefficient, ← fourierAt_apply, he, map_sub,
      fourierAt_apply, fourierAt_apply]
    change Smooth.cellCoefficient one_ne_zero ((hp j).covD k i)
        (Smooth.contDiff_covD k i (hc j)).continuous m -
      Smooth.cellCoefficient one_ne_zero ((hp i).covD k j)
        (Smooth.contDiff_covD k j (hc i)).continuous m = _
    rw [physical_coeff_covD k (hp j) (hc j), physical_coeff_covD k (hp i) (hc i)]
  change Complex.I * (Symbol.component (wave k m) i * _ - Symbol.component (wave k m) j * _) = _
  rw [hext, physicalCoefficients_apply, physicalCoefficients_apply]
  ring

private theorem smoothComplexMultiplier_on_profiles {a : Space n → ℂ}
    (ha : Floquet.Periodic 1 a) (hca : Continuous a) {U : ι → Space n → ℂ}
    (hu : ∀ i, Floquet.Periodic 1 (U i)) (hcu : ∀ i, Continuous (U i)) :
    smoothComplexMultiplier ha hca (physicalCoefficients hu hcu) =
      physicalCoefficients (F := fun i x => a x * U i x)
        (fun i m x => by
          change a (x + Floquet.latticeVector 1 m) * U i (x + Floquet.latticeVector 1 m) =
            a x * U i x
          rw [ha m x, hu i m x])
        (fun i => hca.mul (hcu i)) := by
  apply (cellFourier n ι).injective
  apply Lp.ext
  filter_upwards
    [continuousFourierMultiplier_ae (Smooth.descendCell one_ne_zero ha hca)
      (physicalCoefficients hu hcu), physicalCoefficients_ae hu hcu,
      physicalCoefficients_ae (U := fun i x => a x * U i x)
        (fun i m x => by
          change a (x + Floquet.latticeVector 1 m) * U i (x + Floquet.latticeVector 1 m) =
            a x * U i x
          rw [ha m x, hu i m x]) (fun i => hca.mul (hcu i))]
    with y h₁ h₂ h₃
  obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective (d := n) one_ne_zero y
  rw [show smoothComplexMultiplier ha hca = continuousFourierMultiplier
    (Smooth.descendCell one_ne_zero ha hca) from rfl, h₁,h₂,h₃]
  apply PiLp.ext
  intro i
  simp [profileVector_projection, PiLp.smul_apply, smul_eq_mul]

/-- Fourier synthesis of a single mode is its actual periodic plane-wave profile. -/
private theorem single_plane_ae (q : Lattice n) (v : EuclideanSpace ℂ ι) :
    ∀ᵐ y ∂volume, ∀ x : Space n, Smooth.cellProjection 1 x = y →
      ∀ i, cellFourier n ι (lp.single 2 q v) y i = planeProfile q v i x := by
  rw [← planeProfile_coefficients q v]
  filter_upwards [physicalCoefficients_ae (planeProfile_periodic q v)
    (fun i => (planeProfile_smooth q v i).continuous)] with y hy x hx i
  rw [hy, ← hx, profileVector_projection]

private theorem covD_mul_plane (k k' : Space n) (q : Lattice n) (v : EuclideanSpace ℂ ι)
    {a : Space n → ℂ} (hc : ContDiff ℝ 2 a) (i : ι) (j : Fin n) (x : Space n) :
    Floquet.covD k' j (fun y => a y * planeProfile q v i y) x =
      a x * ((Complex.I * Symbol.component (wave k q) j) * planeProfile q v i x) +
      Floquet.covD (k'-k) j a x * planeProfile q v i x := by
  rw [covD_mul_sub k k' j x (hc.differentiable (by norm_num) x)
      ((planeProfile_smooth q v i).differentiable (by simp) x), planeProfile_covD]

private theorem wedge_sum_apply (c : Fin n → ℂ) (u : ElectricMode n) (j l : Fin n) :
    (∑ i, c i • wedgeAxis i u) (j,l) = c j * u l - c l * u j := by
  have he := map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n × Fin n => ℂ) (j,l))
    (fun i => c i • wedgeAxis i u) Finset.univ
  change (∑ i, c i • wedgeAxis i u) (j,l) = ∑ i, (c i • wedgeAxis i u) (j,l) at he
  rw [he]
  simp only [PiLp.smul_apply, smul_eq_mul, wedgeAxis_apply, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_zero]
  have h (j : Fin n) (a : ℂ) : (∑ i, if j = i then c i * a else 0) = c j * a := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  rw [h, h]

private theorem contraction_sum_apply (c : Fin n → ℂ) (u : MagneticMode n) (l : Fin n) :
    (∑ i, c i • negContractAxis i u) l = -∑ i, c i * u (i,l) := by
  have he := map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n => ℂ) l)
    (fun i => c i • negContractAxis i u) Finset.univ
  change (∑ i, c i • negContractAxis i u) l = ∑ i, (c i • negContractAxis i u) l at he
  rw [he]
  simp only [PiLp.smul_apply, smul_eq_mul, negContractAxis_apply, mul_neg, Finset.sum_neg_distrib]

/-- Smooth multiplication acts on the full electric Fourier graph,
with the exact Leibniz commutator at the momentum difference. -/
theorem smooth_cutoff_exterior (k k' : Space n) {a : Space n → ℂ}
    (hp : Floquet.Periodic 1 a) (hc : ContDiff ℝ 2 a)
    {E : Electric n} {F : Magnetic n} (h : Exterior k E F) :
    Exterior k' (smoothComplexMultiplier hp hc.continuous E)
      (smoothComplexMultiplier hp hc.continuous F + smoothExteriorCommutator (k'-k) hp hc E) := by
  apply exterior_transfer_from_modes k k' _ _ _ _ h
  intro q v
  let E₀ : Electric n := lp.single 2 q v
  let F₀ : Magnetic n := lp.single 2 q (exteriorMode (wave k q) v)
  let U (i : Fin n) (x : Space n) := a x * planeProfile q v i x
  have hUp (i : Fin n) : Floquet.Periodic 1 (U i) := fun m x => by
    unfold U
    rw [hp m x, planeProfile_periodic q v i m x]
  have hUs (i : Fin n) : ContDiff ℝ 2 (U i) :=
    hc.mul ((planeProfile_smooth q v i).of_le (WithTop.coe_le_coe.mpr le_top))
  have hu : smoothComplexMultiplier hp hc.continuous E₀ =
      physicalCoefficients hUp (fun i => (hUs i).continuous) := by
    rw [show E₀ = physicalCoefficients (planeProfile_periodic q v)
      (fun i => (planeProfile_smooth q v i).continuous) from (planeProfile_coefficients q v).symm]
    exact smoothComplexMultiplier_on_profiles hp hc.continuous _ _
  have hf : smoothComplexMultiplier hp hc.continuous F₀ + smoothExteriorCommutator (k'-k) hp hc E₀ =
      physicalCoefficients (exteriorProfile_periodic k' hUp) (exteriorProfile_continuous k' hUs) := by
    apply (cellFourier n (Fin n × Fin n)).injective
    rw [map_add]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add
      (cellFourier n (Fin n × Fin n) (smoothComplexMultiplier hp hc.continuous F₀))
      (cellFourier n (Fin n × Fin n) (smoothExteriorCommutator (k'-k) hp hc E₀)),
      continuousFourierMultiplier_ae (Smooth.descendCell one_ne_zero hp hc.continuous) F₀,
      smoothExteriorCommutator_ae (k'-k) hp hc E₀,
      single_plane_ae q v, single_plane_ae q (exteriorMode (wave k q) v),
      physicalCoefficients_ae (exteriorProfile_periodic k' hUp) (exteriorProfile_continuous k' hUs)]
      with y hsum hmul hcomm he hf htar
    obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective (d := n) one_ne_zero y
    rw [hsum, Pi.add_apply, show smoothComplexMultiplier hp hc.continuous =
      continuousFourierMultiplier (Smooth.descendCell one_ne_zero hp hc.continuous) from rfl,
      hmul, hcomm, htar, Smooth.descendCell_projection]
    apply PiLp.ext
    rintro ⟨i,j⟩
    rw [PiLp.add_apply, PiLp.smul_apply, wedge_sum_apply, smul_eq_mul,
      hf x rfl, he x rfl, he x rfl, profileVector_projection]
    unfold exteriorProfile U derivativeMask
    rw [Smooth.descendCell_projection, Smooth.descendCell_projection, covD_mul_plane k k' q v hc,
      covD_mul_plane k k' q v hc]
    have he : exteriorMode (wave k q) v (i,j) =
        Complex.I * (Symbol.component (wave k q) i * v j - Symbol.component (wave k q) j * v i) := rfl
    simp only [planeProfile, he]
    ring

  change Exterior k' (smoothComplexMultiplier hp hc.continuous E₀)
    (smoothComplexMultiplier hp hc.continuous F₀ + smoothExteriorCommutator (k'-k) hp hc E₀)
  rw [hu,hf]
  exact exterior_of_physical k' hUp hUs

/-- Exact codifferential product rule for smooth complex multiplication on
the full magnetic graph. -/
theorem smooth_cutoff_codifferential (k k' : Space n) {a : Space n → ℂ}
    (hp : Floquet.Periodic 1 a) (hc : ContDiff ℝ 2 a)
    {B : Magnetic n} {D : Electric n} (h : Codifferential k B D) :
    Codifferential k' (smoothComplexMultiplier hp hc.continuous B)
      (smoothComplexMultiplier hp hc.continuous D + smoothCodifferentialCommutator (k'-k) hp hc B) := by
  apply codifferential_transfer_from_modes k k' _ _ _ _ h
  intro q v
  let B₀ : Magnetic n := lp.single 2 q v
  let D₀ : Electric n := lp.single 2 q (codifferentialMode (wave k q) v)
  let U (ij : Fin n × Fin n) (x : Space n) := a x * planeProfile q v ij x
  have hUp (ij : Fin n × Fin n) : Floquet.Periodic 1 (U ij) := fun m x => by
    unfold U
    rw [hp m x, planeProfile_periodic q v ij m x]
  have hUs (ij : Fin n × Fin n) : ContDiff ℝ 2 (U ij) :=
    hc.mul ((planeProfile_smooth q v ij).of_le (WithTop.coe_le_coe.mpr le_top))
  have hu : smoothComplexMultiplier hp hc.continuous B₀ =
      physicalCoefficients hUp (fun i => (hUs i).continuous) := by
    rw [show B₀ = physicalCoefficients (planeProfile_periodic q v)
      (fun i => (planeProfile_smooth q v i).continuous) from (planeProfile_coefficients q v).symm]
    exact smoothComplexMultiplier_on_profiles hp hc.continuous _ _
  let U' (i j : Fin n) := U (i,j)
  have hU'p (i j : Fin n) : Floquet.Periodic 1 (U' i j) := hUp (i,j)
  have hU's (i j : Fin n) : ContDiff ℝ 2 (U' i j) := hUs (i,j)
  have hd : smoothComplexMultiplier hp hc.continuous D₀ + smoothCodifferentialCommutator (k'-k) hp hc B₀ =
      physicalCoefficients (periodic_flux k' hU'p hU's) (continuous_flux k' hU's) := by
    apply (cellFourier n (Fin n)).injective
    rw [map_add]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add
      (cellFourier n (Fin n) (smoothComplexMultiplier hp hc.continuous D₀))
      (cellFourier n (Fin n) (smoothCodifferentialCommutator (k'-k) hp hc B₀)),
      continuousFourierMultiplier_ae (Smooth.descendCell one_ne_zero hp hc.continuous) D₀,
      smoothCodifferentialCommutator_ae (k'-k) hp hc B₀,
      single_plane_ae q v, single_plane_ae q (codifferentialMode (wave k q) v),
      physicalCoefficients_ae (periodic_flux k' hU'p hU's) (continuous_flux k' hU's)]
      with y hsum hmul hcomm he hf htar
    obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective (d := n) one_ne_zero y
    rw [hsum, Pi.add_apply, show smoothComplexMultiplier hp hc.continuous =
      continuousFourierMultiplier (Smooth.descendCell one_ne_zero hp hc.continuous) from rfl,
      hmul, hcomm, htar, Smooth.descendCell_projection]
    apply PiLp.ext
    intro l
    rw [PiLp.add_apply, PiLp.smul_apply, contraction_sum_apply, smul_eq_mul,
      hf x rfl, profileVector_projection]
    have hsub (i : Fin n) : derivativeMask (k'-k) hp hc i (Smooth.cellProjection 1 x) *
        cellFourier n (Fin n × Fin n) B₀ (Smooth.cellProjection 1 x) (i,l) =
        Floquet.covD (k'-k) i a x * planeProfile q v (i,l) x := by
      rw [he x rfl, derivativeMask, Smooth.descendCell_projection]
    simp_rw [hsub]
    change a x * (Physical.phase (Physical.planeMomentum 1 q) x *
      (-Complex.I * ∑ i, Symbol.component (wave k q) i * v (i,l))) -
      (∑ i, Floquet.covD (k'-k) i a x * planeProfile q v (i,l) x) =
      -(∑ i, Floquet.covD k' i (U' i l) x)
    simp_rw [U', U, covD_mul_plane k k' q v hc]
    unfold planeProfile
    rw [Finset.sum_add_distrib, neg_add]
    simp only [sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change Codifferential k' (smoothComplexMultiplier hp hc.continuous B₀)
    (smoothComplexMultiplier hp hc.continuous D₀ + smoothCodifferentialCommutator (k'-k) hp hc B₀)
  rw [hu,hd]
  exact codifferential_of_physical k' hU'p hU's

end MaxwellND.Cell
