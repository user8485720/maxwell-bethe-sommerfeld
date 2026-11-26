import Maxwell.CellMaterial
import Maxwell.PlaneTests
import Maxwell.WaveShift

/-! # Localizing the weak cell curl graph -/

noncomputable section
namespace Maxwell.Fiber

open Set Filter MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction ENNReal

local instance cutoffMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

set_option maxHeartbeats 800000

/-- Constant physical cross multiplication on the polarization space. -/
def axisCross (j : Axis) : Polarization →L[ℂ] Polarization :=
  (-Complex.I) • curlL (Bloch.axisVector j)

private theorem norm_axisCross_le (j : Axis) : ‖axisCross j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  have henergy : energy (Bloch.axisVector j) = 1 := by
    classical
    fin_cases j <;> simp [energy, Bloch.axisVector, Pi.single_apply]
  have h := curl_div_energy (Bloch.axisVector j) v
  rw [henergy, one_mul] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(-Complex.I) • curl (Bloch.axisVector j) v‖ ^ 2 ≤ ‖v‖ ^ 2
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq h

/-- The cell operator induced by a constant Euclidean cross multiplication. -/
def cellAxisCross (j : Axis) : CellL2 →L[ℂ] CellL2 :=
  cellFourier.symm.toLinearIsometry.toContinuousLinearMap.comp
    (((axisCross j).compLpL 2 (volume : Measure Bloch.BrillouinTorus)).comp
      cellFourier.toLinearIsometry.toContinuousLinearMap)

theorem cellAxisCross_ae (j : Axis) (u : CellL2) :
    ∀ᵐ q ∂volume, cellFourier (cellAxisCross j u) q = axisCross j (cellFourier u q) := by
  rw [show cellFourier (cellAxisCross j u) = (axisCross j).compLpL 2 volume (cellFourier u)
    from cellFourier.apply_symm_apply _]
  exact (axisCross j).coeFn_compLpL _

theorem norm_cellAxisCross_apply_le (j : Axis) (u : CellL2) :
    ‖cellAxisCross j u‖ ≤ ‖u‖ := by
  change ‖cellFourier.symm ((axisCross j).compLpL 2 volume (cellFourier u))‖ ≤ _
  rw [cellFourier.symm.norm_map, ← cellFourier.norm_map u]
  let L := (axisCross j).compLpL 2 (volume : Measure Bloch.BrillouinTorus)
  have hn : ‖L‖ ≤ 1 := ((axisCross j).norm_compLpL_le (p := 2)
    (μ := (volume : Measure Bloch.BrillouinTorus))).trans (norm_axisCross_le j)
  calc
    _ ≤ ‖L‖ * ‖cellFourier u‖ := L.le_opNorm _
    _ ≤ 1 * ‖cellFourier u‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    _ = _ := one_mul _

/-- The `∇χ × u` error operator for real component derivatives of a cutoff. -/
def cellCutoffError {T : ℝ} (hT : T ≠ 0) (dχ : Axis → Bloch.Space →ᵇ ℝ)
    (hdp : ∀ j, Bloch.Periodic T (fun x => (dχ j x : ℂ))) : CellL2 →L[ℂ] CellL2 :=
  ∑ j, (cellAxisCross j).comp (cellMaterial hT (dχ j) (hdp j))

/-- The defect uses only the electric/magnetic field multiplied by the
individual cutoff derivatives. This separates the region of localization
from the global norm of the field. -/
theorem norm_cellCutoffError_apply_le {T : ℝ} (hT : T ≠ 0) (dχ : Axis → Bloch.Space →ᵇ ℝ)
    (hdp : ∀ j, Bloch.Periodic T (fun x => (dχ j x : ℂ))) (u : CellL2) :
    ‖cellCutoffError hT dχ hdp u‖ ≤ ∑ j, ‖cellMaterial hT (dχ j) (hdp j) u‖ := by
  simp only [cellCutoffError, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_cellAxisCross_apply_le j _)

theorem norm_cellCutoffError_apply_le_derivatives {T : ℝ} (hT : T ≠ 0) (dχ : Axis → Bloch.Space →ᵇ ℝ)
    (hdp : ∀ j, Bloch.Periodic T (fun x => (dχ j x : ℂ))) (u : CellL2) :
    ‖cellCutoffError hT dχ hdp u‖ ≤ (∑ j, ‖dχ j‖) * ‖u‖ := by
  refine (norm_cellCutoffError_apply_le hT dχ hdp u).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => ((cellMaterial hT (dχ j) (hdp j)).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (norm_cellMaterial_le hT (dχ j) (hdp j)) (norm_nonneg _))

private theorem cutoffTorusSum_ae (s : Finset Axis) (f : Axis → CellTorusL2) :
    ∀ᵐ q ∂volume, (∑ i ∈ s, f i) q = ∑ i ∈ s, f i q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero Polarization 2 (volume : Measure Bloch.BrillouinTorus))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with q h e
    rw [h, Pi.add_apply, e, Finset.sum_insert hi]

theorem cellCutoffError_ae {T : ℝ} (hT : T ≠ 0) (dχ : Axis → Bloch.Space →ᵇ ℝ)
    (hdp : ∀ j, Bloch.Periodic T (fun x => (dχ j x : ℂ))) (u : CellL2) :
    ∀ᵐ q ∂volume, cellFourier (cellCutoffError hT dχ hdp u) q =
      ∑ j, axisCross j (materialOnTorus hT (dχ j) (hdp j) q • cellFourier u q) := by
  let v (j : Axis) := cellMaterial hT (dχ j) (hdp j) u
  have hf : cellFourier (cellCutoffError hT dχ hdp u) =
      ∑ j, cellFourier (cellAxisCross j (v j)) := by
    simp only [cellCutoffError, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, v, map_sum]
  rw [hf]
  filter_upwards [cutoffTorusSum_ae Finset.univ (fun j => cellFourier (cellAxisCross j (v j))),
    ae_all_iff.mpr (fun j => cellAxisCross_ae j (v j)),
    ae_all_iff.mpr (fun j => cellMaterial_ae hT (dχ j) (hdp j) u)] with q hsum hcross hmul
  rw [hsum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hcross j, show cellFourier (v j) q = _ from hmul j]

private theorem covD_cutoff_mul (χ : Bloch.ScalarField) (d : Axis → Bloch.ScalarField) (k : Wave)
    (hχ : Differentiable ℝ χ) (hd : ∀ j x, d j x = Bloch.partialD j χ x)
    (j : Axis) {f : Bloch.ScalarField} (hf : Differentiable ℝ f) (x : Bloch.Space) :
    Bloch.covD k j (χ * f) x = χ x * Bloch.covD k j f x + d j x * f x := by
  rw [hd]
  simp only [Bloch.covD, Bloch.partialD, fderiv_mul (hχ x) (hf x), ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

private theorem covCurl_cutoff_mul
    (χ : Bloch.ScalarField) (d : Axis → Bloch.ScalarField) (k : Wave)
    (hχ : Differentiable ℝ χ) (hd : ∀ j x, d j x = Bloch.partialD j χ x)
    (F : Bloch.VectorField) (hF : ∀ i, Differentiable ℝ (F i)) (i : Axis) (x : Bloch.Space) :
    Bloch.covCurl k (fun l => χ * F l) i x = χ x * Bloch.covCurl k F i x +
      (∑ j, axisCross j (d j x • WithLp.toLp 2 (fun l => F l x))) i := by
  classical
  fin_cases i <;>
    simp [Bloch.curlWith, covD_cutoff_mul χ d k hχ hd _ (hF _), Fin.sum_univ_three,
      axisCross, curlL, curl, Bloch.axisVector, Pi.single_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring_nf <;> simp [Complex.I_sq] <;> abel

private theorem cellCurl_cutoff_smooth {T : ℝ} (hT : T ≠ 0)
    (χ : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic T (fun x => (χ x : ℂ)))
    (hχ : ContDiff ℝ 2 (fun x => (χ x : ℂ)))
    (dχ : Axis → Bloch.Space →ᵇ ℝ)
    (hdp : ∀ j, Bloch.Periodic T (fun x => (dχ j x : ℂ)))
    (hd : ∀ j x, (dχ j x : ℂ) = Bloch.partialD j (fun y => (χ y : ℂ)) x)
    (k : Wave) {F : Bloch.VectorField}
    (hpF : ∀ i, Bloch.Periodic T (F i)) (hcF : ∀ i, ContDiff ℝ 2 (F i)) :
    CellCurl (2 * Real.pi / T) k
      (cellMaterial hT χ hp (cellCoefficients hT hpF (fun i => (hcF i).continuous)))
      (cellMaterial hT χ hp (cellCoefficients hT (Bloch.periodic_covCurl hpF k)
        (fun i => (Bloch.contDiff_covCurl k hcF i).continuous)) +
        cellCutoffError hT dχ hdp (cellCoefficients hT hpF (fun i => (hcF i).continuous))) := by
  let Fχ : Bloch.VectorField := fun i => (fun x => (χ x : ℂ)) * F i
  have hpχ : ∀ i, Bloch.Periodic T (Fχ i) := fun i n x =>
    congrArg₂ (· * ·) (hp n x) (hpF i n x)
  have hcχ : ∀ i, ContDiff ℝ 2 (Fχ i) := fun i => hχ.mul (hcF i)
  let u := cellCoefficients hT hpF (fun i => (hcF i).continuous)
  let c := cellCoefficients hT (Bloch.periodic_covCurl hpF k)
    (fun i => (Bloch.contDiff_covCurl k hcF i).continuous)
  let cχ := cellCoefficients hT (Bloch.periodic_covCurl hpχ k)
    (fun i => (Bloch.contDiff_covCurl k hcχ i).continuous)
  have hu : cellMaterial hT χ hp u = cellCoefficients hT hpχ (fun i => (hcχ i).continuous) :=
    cellMaterial_cellVector hT χ hp hpF (fun i => (hcF i).continuous)
  have heq : cχ = cellMaterial hT χ hp c + cellCutoffError hT dχ hdp u := by
    apply cellFourier.injective
    rw [map_add]
    let U := cellVector hT hpF (fun i => (hcF i).continuous)
    let C := cellVector hT (Bloch.periodic_covCurl hpF k)
      (fun i => (Bloch.contDiff_covCurl k hcF i).continuous)
    let D := cellVector hT (Bloch.periodic_covCurl hpχ k)
      (fun i => (Bloch.contDiff_covCurl k hcχ i).continuous)
    let P := cellFourier (cellMaterial hT χ hp c)
    let Q := cellFourier (cellCutoffError hT dχ hdp u)
    have eU : cellFourier u = U := cellFourier.apply_symm_apply U
    have eC : cellFourier c = C := cellFourier.apply_symm_apply C
    have eD : cellFourier cχ = D := cellFourier.apply_symm_apply D
    rw [eD]
    change D = P + Q
    apply Lp.ext
    filter_upwards [Lp.coeFn_add P Q, cellMaterial_ae hT χ hp c, cellCutoffError_ae hT dχ hdp u,
      cellVector_ae hT hpF (fun i => (hcF i).continuous),
      cellVector_ae hT (Bloch.periodic_covCurl hpF k) (fun i => (Bloch.contDiff_covCurl k hcF i).continuous),
      cellVector_ae hT (Bloch.periodic_covCurl hpχ k) (fun i => (Bloch.contDiff_covCurl k hcχ i).continuous)]
      with q hsum hmat herr huq hcq hdq
    rw [hsum, Pi.add_apply, show P q = _ from hmat, show Q q = _ from herr, eU, eC,
      show U q = _ from huq, show C q = _ from hcq, show D q = _ from hdq]
    obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
    apply PiLp.ext
    intro i
    simp only [descendCell_projection, materialOnTorus_projection,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact covCurl_cutoff_mul _ (fun j y => (dχ j y : ℂ)) k (hχ.differentiable (by norm_num)) hd F
      (fun j => (hcF j).differentiable (by norm_num)) i x
  change CellCurl _ k (cellMaterial hT χ hp u) (cellMaterial hT χ hp c + cellCutoffError hT dχ hdp u)
  rw [hu, ← heq]
  exact cellCurl_covCurl hT hpχ hcχ k

private theorem cellCurl_single (a : ℝ) (k : Wave) (n : Lattice) (v : Polarization) :
    CellCurl a k (lp.single 2 n v) (lp.single 2 n (curl (wave a k n) v)) := by
  classical
  intro m
  by_cases h : m = n
  · subst m
    simp
  · change curlL (wave a k m) ((lp.single 2 n v : CellL2) m) =
      (lp.single 2 n (curl (wave a k n) v) : CellL2) m
    rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, map_zero]

private theorem cellCurl_cutoff_single {T : ℝ} (hT : T ≠ 0)
    (χ : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic T (fun x => (χ x : ℂ)))
    (hχ : ContDiff ℝ 2 (fun x => (χ x : ℂ)))
    (dχ : Axis → Bloch.Space →ᵇ ℝ)
    (hdp : ∀ j, Bloch.Periodic T (fun x => (dχ j x : ℂ)))
    (hd : ∀ j x, (dχ j x : ℂ) = Bloch.partialD j (fun y => (χ y : ℂ)) x)
    (k : Wave) (n : Lattice) (v : Polarization) :
    CellCurl (2 * Real.pi / T) k
      (cellMaterial hT χ hp (lp.single 2 n v))
      (cellMaterial hT χ hp (lp.single 2 n (curl (wave (2 * Real.pi / T) k n) v)) +
        cellCutoffError hT dχ hdp (lp.single 2 n v)) := by
  let hpF := planeVector_periodic hT n v
  let hcF (i : Axis) := planeVector_contDiff T n v i (r := 2)
  have hc := cellCurl_covCurl hT hpF hcF k
  have hu : cellCoefficients hT hpF (fun i => (hcF i).continuous) = lp.single 2 n v :=
    cellCoefficients_planeVector hT n v
  rw [hu] at hc
  have he : cellCoefficients hT (Bloch.periodic_covCurl hpF k)
      (fun i => (Bloch.contDiff_covCurl k hcF i).continuous) =
      lp.single 2 n (curl (wave (2 * Real.pi / T) k n) v) := by
    apply lp.ext
    funext m
    exact (hc m).symm.trans (cellCurl_single (2 * Real.pi / T) k n v m)
  simpa only [hu, he] using cellCurl_cutoff_smooth hT χ hp hχ dχ hdp hd k hpF hcF

private theorem cellCurl_finset_sum {a : ℝ} {k : Wave} {J : Type*} (s : Finset J)
    (u c : J → CellL2) (h : ∀ j ∈ s, CellCurl a k (u j) (c j)) :
    CellCurl a k (∑ j ∈ s, u j) (∑ j ∈ s, c j) := by
  intro n
  simp only [lp.coeFn_sum, Finset.sum_apply]
  change curlL (wave a k n) (∑ j ∈ s, u j n) = ∑ j ∈ s, c j n
  rw [map_sum]
  exact Finset.sum_congr rfl fun j hj => h j hj n

/-- A pair of bounded coefficient operators that obeys the curl product
rule on each Fourier mode obeys it on the full weak graph. -/
theorem cellCurl_from_fourierModes (a : ℝ) (k k' : Wave) (M R : CellL2 →L[ℂ] CellL2)
    (hmode₀ : ∀ n : Lattice, ∀ v : Polarization,
      CellCurl a k' (M (lp.single 2 n v))
        (M (lp.single 2 n (curl (wave a k n) v)) + R (lp.single 2 n v)))
    {u c : CellL2} (h : CellCurl a k u c) :
    CellCurl a k' (M u) (M c + R u) := by
  classical
  let U (n : Lattice) : CellL2 := lp.single 2 n (u n)
  let C (n : Lattice) : CellL2 := lp.single 2 n (c n)
  have hU : Tendsto (fun s : Finset Lattice => ∑ n ∈ s, U n) atTop (𝓝 u) :=
    lp.hasSum_single (p := 2) (by norm_num) u
  have hC : Tendsto (fun s : Finset Lattice => ∑ n ∈ s, C n) atTop (𝓝 c) :=
    lp.hasSum_single (p := 2) (by norm_num) c
  have hmode (n : Lattice) : CellCurl a k' (M (U n)) (M (C n) + R (U n)) := by
    have heq : C n = (lp.single 2 n (curl (wave a k n) (u n)) : CellL2) :=
      congrArg (fun v : Polarization => (lp.single 2 n v : CellL2)) (h n).symm
    rw [heq]
    exact hmode₀ n (u n)
  have hg (s : Finset Lattice) :
      CellCurl a k' (M (∑ n ∈ s, U n))
        (M (∑ n ∈ s, C n) + R (∑ n ∈ s, U n)) := by
    have ht := cellCurl_finset_sum s (fun n => M (U n)) (fun n => M (C n) + R (U n))
      (fun n _ => hmode n)
    simpa only [map_sum, Finset.sum_add_distrib] using ht
  have hMu : Tendsto (fun s : Finset Lattice => M (∑ n ∈ s, U n)) atTop (𝓝 (M u)) :=
    (M.continuous.tendsto u).comp hU
  have hMc : Tendsto (fun s : Finset Lattice => M (∑ n ∈ s, C n)) atTop (𝓝 (M c)) :=
    (M.continuous.tendsto c).comp hC
  have hRu : Tendsto (fun s : Finset Lattice => R (∑ n ∈ s, U n)) atTop (𝓝 (R u)) :=
    (R.continuous.tendsto u).comp hU
  have hlim : Tendsto (fun s : Finset Lattice =>
      (M (∑ n ∈ s, U n), M (∑ n ∈ s, C n) + R (∑ n ∈ s, U n))) atTop
      (𝓝 (M u, M c + R u)) := hMu.prodMk_nhds (hMc.add hRu)
  have hmem : ∀ᶠ s : Finset Lattice in atTop,
      (M (∑ n ∈ s, U n), M (∑ n ∈ s, C n) + R (∑ n ∈ s, U n)) ∈
        {p : CellL2 × CellL2 | CellCurl a k' p.1 p.2} :=
    Eventually.of_forall hg
  exact (isClosed_cellCurl a k').mem_of_tendsto hlim hmem

/-- Multiplication by a smooth periodic cutoff on the full weak cell curl
graph obeys `curlₖ(χ u) = χ curlₖ u + ∇χ × u` for all graph fields `u`. -/
protected theorem CellCurl.cutoff {T : ℝ} (hT : T ≠ 0)
    (χ : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic T (fun x => (χ x : ℂ)))
    (hχ : ContDiff ℝ 2 (fun x => (χ x : ℂ)))
    (dχ : Axis → Bloch.Space →ᵇ ℝ)
    (hdp : ∀ j, Bloch.Periodic T (fun x => (dχ j x : ℂ)))
    (hd : ∀ j x, (dχ j x : ℂ) = Bloch.partialD j (fun y => (χ y : ℂ)) x)
    {k : Wave} {u c : CellL2} (h : CellCurl (2 * Real.pi / T) k u c) :
    CellCurl (2 * Real.pi / T) k (cellMaterial hT χ hp u)
      (cellMaterial hT χ hp c + cellCutoffError hT dχ hdp u) :=
  cellCurl_from_fourierModes (2 * Real.pi / T) k k (cellMaterial hT χ hp) (cellCutoffError hT dχ hdp)
    (cellCurl_cutoff_single hT χ hp hχ dχ hdp hd k) h

/-- The cutoff changes the material in a pair only where its value is zero.
This applies to measurable materials with specified torus multiplier action. -/
theorem cutoff_intertwines_materials {T : ℝ} (hT : T ≠ 0)
    (χ : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic T (fun x => (χ x : ℂ)))
    (A B : CellL2 →L[ℂ] CellL2) (a b : Bloch.BrillouinTorus → ℂ)
    (hA : ∀ u, ∀ᵐ q ∂volume, cellFourier (A u) q = a q • cellFourier u q)
    (hB : ∀ u, ∀ᵐ q ∂volume, cellFourier (B u) q = b q • cellFourier u q)
    (hm : ∀ᵐ q ∂volume, materialOnTorus hT χ hp q * a q = b q * materialOnTorus hT χ hp q)
    (u : CellL2) :
    cellMaterial hT χ hp (A u) = B (cellMaterial hT χ hp u) := by
  apply cellFourier.injective
  apply Lp.ext
  filter_upwards [cellMaterial_ae hT χ hp (A u), hA u, hB (cellMaterial hT χ hp u),
    cellMaterial_ae hT χ hp u, hm] with q h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄, smul_smul, smul_smul, h₅]

/-- A cutoff localizes both weak Maxwell equations, including inhomogeneous
residuals, and permits a different material that agrees on the retained region. -/
theorem cellCurl_cutoff_pair {T : ℝ} (hT : T ≠ 0)
    (χ : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic T (fun x => (χ x : ℂ)))
    (hχ : ContDiff ℝ 2 (fun x => (χ x : ℂ)))
    (dχ : Axis → Bloch.Space →ᵇ ℝ)
    (hdp : ∀ j, Bloch.Periodic T (fun x => (dχ j x : ℂ)))
    (hd : ∀ j x, (dχ j x : ℂ) = Bloch.partialD j (fun y => (χ y : ℂ)) x)
    {k : Wave} {z : ℂ} (A B : CellL2 →L[ℂ] CellL2)
    (hm : ∀ u, cellMaterial hT χ hp (A u) = B (cellMaterial hT χ hp u))
    {H E f g : CellL2} (hH : CellCurl (2 * Real.pi / T) k H (A E + f))
    (hE : CellCurl (2 * Real.pi / T) k E (z • H + g)) :
    let M := cellMaterial hT χ hp
    let R := cellCutoffError hT dχ hdp
    CellCurl (2 * Real.pi / T) k (M H) (B (M E) + (M f + R H)) ∧
      CellCurl (2 * Real.pi / T) k (M E) (z • M H + (M g + R E)) := by
  let M := cellMaterial hT χ hp
  have hcutH := hH.cutoff hT χ hp hχ dχ hdp hd
  have hcutE := hE.cutoff hT χ hp hχ dχ hdp hd
  constructor
  · simpa only [map_add, hm, add_assoc] using hcutH
  · simpa only [map_add, map_smul, add_assoc] using hcutE

/-- A smooth majorant of the derivative supports localizes the cutoff error
to the field restricted by that majorant. -/
theorem norm_cellCutoffError_apply_le_localized {T : ℝ} (hT : T ≠ 0)
    (dχ : Axis → Bloch.Space →ᵇ ℝ)
    (hdp : ∀ j, Bloch.Periodic T (fun x => (dχ j x : ℂ)))
    (g : Bloch.Space →ᵇ ℝ) (hg : Bloch.Periodic T (fun x => (g x : ℂ)))
    (D : Axis → ℝ) (hD : ∀ j x, |dχ j x| ≤ D j * |g x|) (u : CellL2) :
    ‖cellCutoffError hT dχ hdp u‖ ≤ (∑ j, D j) * ‖cellMaterial hT g hg u‖ := by
  refine (norm_cellCutoffError_apply_le hT dχ hdp u).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [← cellFourier.norm_map (cellMaterial hT (dχ j) (hdp j) u),
    ← cellFourier.norm_map (cellMaterial hT g hg u)]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [cellMaterial_ae hT (dχ j) (hdp j) u, cellMaterial_ae hT g hg u] with q h₁ h₂
  rw [h₁, h₂, norm_smul, norm_smul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  simpa only [materialOnTorus_projection, Complex.norm_real, Real.norm_eq_abs] using hD j x

end Maxwell.Fiber
