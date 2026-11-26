import MaxwellND.NestedCutoff
import MaxwellND.CutoffProduct

/-! The concrete nested collars and their full graph estimates. -/

noncomputable section
namespace MaxwellND.Cell

open Filter MeasureTheory Set
open Maxwell (InvariantUnder)
open MaxwellND.NestedCutoff MaxwellND.SmoothComposite
open scoped BoundedContinuousFunction ContDiff ENNReal BigOperators

local instance sharpCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance sharpCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n : ℕ}

/-- Clamp the levels past the outermost cutoff, so every member is supported
in the insertion strip. No clamp is active through the \(2n+1\) levels used. -/
def collarMask (n : ℕ) (w : ℝ) (j : ℕ) : Space n → ℝ :=
  nestedFaceCutoff n w (min j (2*n+1))

theorem collarMask_smooth (n : ℕ) (w : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (collarMask n w j) :=
  nestedFaceCutoff_smooth n _ _

theorem collarMask_periodic (n : ℕ) (w : ℝ) (j : ℕ) :
    InvariantUnder latticeTranslate (collarMask n w j) :=
  nestedFaceCutoff_periodic n _ _

theorem collarMask_zero_off {w : ℝ} (hw : 0 < w) (j : ℕ) {x : Space n}
    (hx : x ∉ stripe w) : collarMask n w j x = 0 := by
  apply nestedFaceCutoff_eq_zero_off n hw _ hx
  have h := min_le_right j (2*n+1)
  omega

theorem collarMask_one_inside {w : ℝ} (hw : 0 < w) {x : Space n}
    (hx : x ∈ stripe (w / ((2*(n : ℝ)+3) * Real.pi))) : collarMask n w 0 x = 1 := by
  simpa [collarMask] using nestedFaceCutoff_eq_one_on_inner n hw hx

def collarMaskPeriodic (n : ℕ) (w : ℝ) (j : ℕ) :
    Floquet.Periodic 1 (fun x : Space n => (collarMask n w j x : ℂ)) :=
  real_periodic_complex (physicalPeriodic_of_invariant (collarMask_periodic n w j))

def collarMaskSmooth₂ (n : ℕ) (w : ℝ) (j : ℕ) :
    ContDiff ℝ 2 (fun x : Space n => (collarMask n w j x : ℂ)) :=
  (Complex.ofRealCLM.contDiff.comp (collarMask_smooth n w j)).of_le
    (WithTop.coe_le_coe.mpr le_top)

/-- The concrete bounded multipliers on both magnetic and electric forms. -/
def actualCollarCutoff (n : ℕ) (w : ℝ) (j : ℕ) : TorusCutoff n where
  χ := realOnCell (physicalPeriodic_of_invariant (collarMask_periodic n w j))
    (collarMask_smooth n w j).continuous
  e := smoothComplexMultiplier (collarMaskPeriodic n w j) (collarMaskSmooth₂ n w j).continuous
  b := smoothComplexMultiplier (collarMaskPeriodic n w j) (collarMaskSmooth₂ n w j).continuous
  e_ae u := by
    filter_upwards [continuousFourierMultiplier_ae
      (Smooth.descendCell one_ne_zero (collarMaskPeriodic n w j) (collarMaskSmooth₂ n w j).continuous)
      u] with q h
    obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective (d := n) one_ne_zero q
    rw [realOnCell_projection]
    simpa [smoothComplexMultiplier, Smooth.descendCell_projection] using h
  b_ae u := by
    filter_upwards [continuousFourierMultiplier_ae
      (Smooth.descendCell one_ne_zero (collarMaskPeriodic n w j) (collarMaskSmooth₂ n w j).continuous)
      u] with q h
    obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective (d := n) one_ne_zero q
    rw [realOnCell_projection]
    simpa [smoothComplexMultiplier, Smooth.descendCell_projection] using h

@[simp] theorem actualCollarCutoff_projection (n : ℕ) (w : ℝ) (j : ℕ) (x : Space n) :
    (actualCollarCutoff n w j).χ (Smooth.cellProjection 1 x) = collarMask n w j x := by
  unfold actualCollarCutoff
  exact realOnCell_projection _ _ x

def actualCollarCommutator (k : Symbol.Wavevector n) (w : ℝ) (j : ℕ) :
    CollarCommutator k (actualCollarCutoff n w j) where
  d := smoothExteriorCommutator 0 (collarMaskPeriodic n w j) (collarMaskSmooth₂ n w j)
  δ := smoothCodifferentialCommutator 0 (collarMaskPeriodic n w j) (collarMaskSmooth₂ n w j)
  exterior h := by
    have h' := smooth_cutoff_exterior k k (collarMaskPeriodic n w j) (collarMaskSmooth₂ n w j) h
    simpa only [sub_self, actualCollarCutoff] using h'
  codifferential h := by
    have h' := smooth_cutoff_codifferential k k (collarMaskPeriodic n w j) (collarMaskSmooth₂ n w j) h
    simpa only [sub_self, actualCollarCutoff] using h'

/-- Dimension-dependent constant controlling both graph commutators. -/
def collarCommutatorConstant (n : ℕ) : ℝ :=
  faceCutoffDerivativeConstant n * ((∑ i : Fin n, ‖wedgeAxis i‖) + ∑ i : Fin n, ‖negContractAxis i‖)

theorem collarCommutatorConstant_nonneg (n : ℕ) : 0 ≤ collarCommutatorConstant n := by
  unfold collarCommutatorConstant
  exact mul_nonneg (faceCutoffDerivativeConstant_nonneg n)
    (add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _))

private theorem derivativeMask_collar_bound {w : ℝ} (hw : 0 < w) {j : ℕ} (hj : j ≤ 2*n)
    (i : Fin n) (q : Torus n) :
    ‖derivativeMask 0 (collarMaskPeriodic n w j) (collarMaskSmooth₂ n w j) i q‖ ≤
      faceCutoffDerivativeConstant n / w * |(actualCollarCutoff n w (j+1)).χ q| := by
  obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective (d := n) one_ne_zero q
  rw [actualCollarCutoff_projection, derivativeMask, Smooth.descendCell_projection]
  unfold Floquet.covD Floquet.partialD
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
  have hmin : min j (2*n+1) = j := min_eq_left (by omega)
  have hnext : min (j+1) (2*n+1) = j+1 := min_eq_left (by omega)
  unfold collarMask
  rw [hmin, hnext]
  have hd : fderiv ℝ (fun x : Space n => (nestedFaceCutoff n w j x : ℂ)) x
      (Floquet.axisVector i) = (faceCutoffD n w j i x : ℂ) := by
    have hh := (Complex.ofRealCLM.hasFDerivAt (x := nestedFaceCutoff n w j x)).comp x
      ((nestedFaceCutoff_smooth n w j).differentiable (by simp) x).hasFDerivAt
    change (fderiv ℝ (Complex.ofRealCLM ∘ nestedFaceCutoff n w j) x) _ = _
    rw [hh.fderiv]
    rfl
  rw [hd, Complex.norm_real, Real.norm_eq_abs]
  exact abs_faceCutoffD_le n hw (by omega) i x

private theorem norm_axis_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : Fin n → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ))
    (g : Fin n → ℂ) {R : ℝ} (hR : ∀ i, ‖g i‖ ≤ R) (v : EuclideanSpace ℂ ι) :
    ‖∑ i, g i • L i v‖ ≤ (R * ∑ i, ‖L i‖) * ‖v‖ := by
  calc
    _ ≤ ∑ i, ‖g i • L i v‖ := norm_sum_le _ _
    _ ≤ ∑ i, R * (‖L i‖ * ‖v‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (hR i) ((L i).le_opNorm v) (norm_nonneg _) ((norm_nonneg _).trans (hR i))
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

theorem actualCollarCommutator_d_bound (k : Symbol.Wavevector n) {w : ℝ} (hw : 0 < w)
    {j : ℕ} (hj : j ≤ 2*n) (E : Electric n) :
    ∀ᵐ q ∂volume, ‖cellFourier n (Fin n × Fin n) ((actualCollarCommutator k w j).d E) q‖ ≤
      collarCommutatorConstant n / w *
        ‖cellFourier n (Fin n) ((actualCollarCutoff n w (j+1)).e E) q‖ := by
  filter_upwards [smoothExteriorCommutator_ae 0 (collarMaskPeriodic n w j)
    (collarMaskSmooth₂ n w j) E, (actualCollarCutoff n w (j+1)).e_ae E] with q hR hE
  change ‖cellFourier n _ (smoothExteriorCommutator 0 (collarMaskPeriodic n w j)
    (collarMaskSmooth₂ n w j) E) q‖ ≤ _
  rw [hR, hE, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  apply (norm_axis_sum wedgeAxis _ (fun i => derivativeMask_collar_bound hw hj i q) _).trans
  unfold collarCommutatorConstant
  calc
    _ = faceCutoffDerivativeConstant n / w * (∑ i : Fin n, ‖wedgeAxis i‖) *
        (|(actualCollarCutoff n w (j+1)).χ q| * ‖cellFourier n (Fin n) E q‖) := by ring
    _ ≤ _ := by
      have h₁ : (∑ i : Fin n, ‖wedgeAxis i‖) ≤
          (∑ i : Fin n, ‖wedgeAxis i‖) + ∑ i : Fin n, ‖negContractAxis i‖ :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      have h₂ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₁ (div_nonneg (faceCutoffDerivativeConstant_nonneg n) hw.le))
        (mul_nonneg (abs_nonneg ((actualCollarCutoff n w (j+1)).χ q))
          (norm_nonneg (cellFourier n (Fin n) E q)))
      convert h₂ using 1
      ring

theorem actualCollarCommutator_δ_bound (k : Symbol.Wavevector n) {w : ℝ} (hw : 0 < w)
    {j : ℕ} (hj : j ≤ 2*n) (B : Magnetic n) :
    ∀ᵐ q ∂volume, ‖cellFourier n (Fin n) ((actualCollarCommutator k w j).δ B) q‖ ≤
      collarCommutatorConstant n / w *
        ‖cellFourier n (Fin n × Fin n) ((actualCollarCutoff n w (j+1)).b B) q‖ := by
  filter_upwards [smoothCodifferentialCommutator_ae 0 (collarMaskPeriodic n w j)
    (collarMaskSmooth₂ n w j) B, (actualCollarCutoff n w (j+1)).b_ae B] with q hR hB
  change ‖cellFourier n _ (smoothCodifferentialCommutator 0 (collarMaskPeriodic n w j)
    (collarMaskSmooth₂ n w j) B) q‖ ≤ _
  rw [hR, hB, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  apply (norm_axis_sum negContractAxis _ (fun i => derivativeMask_collar_bound hw hj i q) _).trans
  unfold collarCommutatorConstant
  calc
    _ = faceCutoffDerivativeConstant n / w * (∑ i : Fin n, ‖negContractAxis i‖) *
        (|(actualCollarCutoff n w (j+1)).χ q| * ‖cellFourier n (Fin n × Fin n) B q‖) := by ring
    _ ≤ _ := by
      have h₁ : (∑ i : Fin n, ‖negContractAxis i‖) ≤
          (∑ i : Fin n, ‖wedgeAxis i‖) + ∑ i : Fin n, ‖negContractAxis i‖ :=
        le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      have h₂ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₁ (div_nonneg (faceCutoffDerivativeConstant_nonneg n) hw.le))
        (mul_nonneg (abs_nonneg ((actualCollarCutoff n w (j+1)).χ q))
          (norm_nonneg (cellFourier n (Fin n × Fin n) B q)))
      convert h₂ using 1
      ring


theorem actualCollarCutoff_bound (n : ℕ) (w : ℝ) (j : ℕ) (q : Torus n) :
    |(actualCollarCutoff n w j).χ q| ≤ 1 := by
  obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective (d := n) one_ne_zero q
  rw [actualCollarCutoff_projection]
  have hb := nestedFaceCutoff_bounds n w (min j (2*n+1)) x
  exact (abs_of_nonneg hb.1).trans_le hb.2

theorem actualCollarCutoff_first_mono {w : ℝ} (hw : 0 < w) (q : Torus n) :
    |(actualCollarCutoff n w 0).χ q| ≤ |(actualCollarCutoff n w 1).χ q| := by
  obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective (d := n) one_ne_zero q
  simp only [actualCollarCutoff_projection]
  have h : min 1 (2*n+1) = 1 := min_eq_left (by omega)
  simpa only [collarMask, zero_min, h] using abs_nestedFaceCutoff_le_next n hw 0 x

/-- The compressed seed on its entire unit cell, before restricting it
to the strip. -/
def fullSeedOnTorus (s : Space n →ᵇ ℝ) (hs : InvariantUnder latticeTranslate s) :
    C(Torus n, ℝ) :=
  realOnCell (physicalPeriodic_of_invariant hs) s.continuous

theorem actualCollarCutoff_support {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2)
    (b s : Space n →ᵇ ℝ) (hb : InvariantUnder latticeTranslate b)
    (hs : InvariantUnder latticeTranslate s) (j : ℕ) (q : Torus n) :
    (actualCollarCutoff n w j).χ q ≠ 0 →
      piecewiseCompositeOnTorus w b s hb hs q = fullSeedOnTorus s hs q := by
  obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective (d := n) one_ne_zero q
  rw [actualCollarCutoff_projection, piecewiseCompositeOnTorus_projection hw hw']
  intro h
  have hmem : x ∈ stripe w := by
    by_contra hc
    exact h (collarMask_zero_off hw j hc)
  unfold fullSeedOnTorus
  rw [realOnCell_projection]
  simp [piecewiseComposite, hmem]

/-- A sharp strip pair admits the concrete \(2n\)-step estimate at all
quasimomenta. A fixed strip width suffices once \(w^{-1}\le \sqrt{N}\). -/
theorem localize_sharp_pair {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2)
    (b s : Space n →ᵇ ℝ) (hb : InvariantUnder latticeTranslate b)
    (hs : InvariantUnder latticeTranslate s)
    {M : ℝ}
    (hA : ∀ᵐ x ∂volume, |piecewiseCompositeOnTorus w b s hb hs x| ≤ M)
    (hS : ∀ᵐ x ∂volume, |fullSeedOnTorus s hs x| ≤ M)
    {k : Symbol.Wavevector n} {N K freq : ℝ} (hN : 0 < N) (hK : 0 ≤ K)
    (hwidth : w⁻¹ ≤ Real.sqrt N)
    {B : Magnetic n} {E : Electric n} (hnorm : ‖B‖ + ‖E‖ ≤ 1)
    (hp : FrequencyPair k
      (scalarMaterial _ (piecewiseCompositeOnTorus_measurable w b s hb hs).aemeasurable hA) freq B E)
    (hfreq : freq ≠ 0)
    (hseed : SeedEstimate k
      (scalarMaterial _ (fullSeedOnTorus s hs).continuous.measurable.aemeasurable hS) freq (K/N)) :
    let U := B - (actualCollarCutoff n w 0).b B
    let V := E - (actualCollarCutoff n w 0).e E
    let R := actualCollarCommutator k w 0
    let D := collarCommutatorConstant n
    Exterior k V ((freq : ℂ) • U - R.d E) ∧
      Codifferential k U ((freq : ℂ) •
        scalarMaterial _ (piecewiseCompositeOnTorus_measurable w b s hb hs).aemeasurable hA V - R.δ B) ∧
      ‖B-U‖ + ‖E-V‖ ≤ (K*D)^(2*n) / N^n ∧
      ‖R.d E‖ + ‖R.δ B‖ ≤ (D * (K*D)^(2*n)) * Real.sqrt N / N^n := by
  have hg : collarCommutatorConstant n / w ≤ collarCommutatorConstant n * Real.sqrt N := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hwidth (collarCommutatorConstant_nonneg _)
  apply localize_frequency_pair (piecewiseCompositeOnTorus_measurable w b s hb hs).aemeasurable
    (fullSeedOnTorus s hs).continuous.measurable.aemeasurable hA hS hN hK
    (collarCommutatorConstant_nonneg _) (actualCollarCutoff n w) (actualCollarCommutator k w)
    (fun j => ae_of_all _ (actualCollarCutoff_support hw hw' b s hb hs j))
    (ae_of_all _ (actualCollarCutoff_bound n w (2*n+1)))
    (ae_of_all _ (actualCollarCutoff_first_mono hw)) hnorm hp hfreq hseed
  · intro j hj
    apply (actualCollarCommutator_d_bound k hw hj E).mono
    intro q hq
    exact hq.trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  · intro j hj
    apply (actualCollarCommutator_δ_bound k hw hj B).mono
    intro q hq
    exact hq.trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))

end MaxwellND.Cell
