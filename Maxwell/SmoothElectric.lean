import Maxwell.BlochCharacter
import Maxwell.CellEigenspace
import Maxwell.DiagonalMaterial
import Maxwell.PlaneTests

/-! # Smooth electric Bloch solutions in the Fourier cell eigenspace -/

noncomputable section

namespace Maxwell.Separation.Smooth

open Fiber Filter MeasureTheory
open scoped BoundedContinuousFunction ContDiff InnerProductSpace

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

private theorem coefficients_add {P : ℝ} (hP : P ≠ 0) {F G : Bloch.VectorField}
    (hF : ∀ i, Bloch.Periodic P (F i)) (cF : ∀ i, Continuous (F i))
    (hG : ∀ i, Bloch.Periodic P (G i)) (cG : ∀ i, Continuous (G i)) :
    cellCoefficients (F := F + G) hP
        (fun i n x => congrArg₂ (· + ·) (hF i n x) (hG i n x))
        (fun i => (cF i).add (cG i)) =
      cellCoefficients hP hF cF + cellCoefficients hP hG cG := by
  unfold cellCoefficients
  rw [← map_add]
  congr 1
  apply Lp.ext
  filter_upwards [cellVector_ae hP
    (fun i n x => congrArg₂ (· + ·) (hF i n x) (hG i n x))
    (fun i => (cF i).add (cG i)), cellVector_ae hP hF cF, cellVector_ae hP hG cG,
    Lp.coeFn_add (cellVector hP hF cF) (cellVector hP hG cG)] with q hsum hFq hGq h
  change (cellVector hP hF cF + cellVector hP hG cG) q =
    cellVector hP hF cF q + cellVector hP hG cG q at h
  rw [hsum, h, hFq, hGq]
  obtain ⟨x, rfl⟩ := cellProjection_surjective hP q
  apply PiLp.ext
  intro i
  simp only [PiLp.add_apply, descendCell_projection]

private theorem coefficients_smul {P : ℝ} (hP : P ≠ 0) (a : ℂ) {F : Bloch.VectorField}
    (hF : ∀ i, Bloch.Periodic P (F i)) (cF : ∀ i, Continuous (F i)) :
    cellCoefficients (F := a • F) hP (fun i n x => congrArg (a * ·) (hF i n x))
        (fun i => continuous_const.mul (cF i)) = a • cellCoefficients hP hF cF := by
  unfold cellCoefficients
  rw [← map_smul]
  congr 1
  apply Lp.ext
  filter_upwards [cellVector_ae hP (F := a • F) (fun i n x => congrArg (a * ·) (hF i n x))
    (fun i => continuous_const.mul (cF i)), cellVector_ae hP hF cF,
    Lp.coeFn_smul a (cellVector hP hF cF)] with q hmul hFq h
  change (a • cellVector hP hF cF) q = a • cellVector hP hF cF q at h
  rw [hmul, h, hFq]
  obtain ⟨x, rfl⟩ := cellProjection_surjective hP q
  apply PiLp.ext
  intro i
  simp only [PiLp.smul_apply, descendCell_projection, Pi.smul_apply, smul_eq_mul]

private theorem coefficients_congr {P : ℝ} (hP : P ≠ 0) {F G : Bloch.VectorField}
    (hF : ∀ i, Bloch.Periodic P (F i)) (cF : ∀ i, Continuous (F i))
    (hG : ∀ i, Bloch.Periodic P (G i)) (cG : ∀ i, Continuous (G i))
    (h : F = G) : cellCoefficients hP hF cF = cellCoefficients hP hG cG := by
  subst G
  rfl

private theorem coefficients_injective {P : ℝ} (hP : P ≠ 0) {F G : Bloch.VectorField}
    (hF : ∀ i, Bloch.Periodic P (F i)) (cF : ∀ i, Continuous (F i))
    (hG : ∀ i, Bloch.Periodic P (G i)) (cG : ∀ i, Continuous (G i))
    (h : cellCoefficients hP hF cF = cellCoefficients hP hG cG) : F = G := by
  have he := cellFourier.symm.injective h
  funext i x
  have hae : (descendCell hP (hF i) (cF i) : Bloch.BrillouinTorus → ℂ) =ᵐ[volume]
      (descendCell hP (hG i) (cG i) : Bloch.BrillouinTorus → ℂ) := by
    filter_upwards [cellVector_ae hP hF cF, cellVector_ae hP hG cG] with q hFq hGq
    rw [he, hGq] at hFq
    exact congrArg (fun v : Polarization => v i) hFq.symm
  have hfun := (Continuous.ae_eq_iff_eq volume
    (descendCell hP (hF i) (cF i)).continuous
    (descendCell hP (hG i) (cG i)).continuous).mp hae
  simpa only [descendCell_projection] using congrFun hfun (cellProjection P x)

private def underlying (F : Vector A) : Bloch.VectorField := fun i => (F i).val

private theorem underlying_curl (F : Vector A) :
    underlying (Separation.curl calculus F) = Bloch.curl (underlying F) := by
  funext i x
  fin_cases i <;> rfl

private theorem smooth_le (g : A) : ContDiff ℝ 2 g.val :=
  (smooth g).of_le (WithTop.coe_le_coe.mpr le_top)

/-- The periodic-gauge Fourier coefficients of a smooth Bloch vector. -/
def blochVectorCoefficients {P : ℝ} (hP : P ≠ 0) (k : X) {F : Vector A}
    (hF : ∀ i, F i ∈ blochSpace P (coordinateCharacter P k)) : CellL2 :=
  cellCoefficients (F := periodicGauge k (underlying F)) hP
    (periodicGauge_periodic (fun i => mem_blochSpace_coordinateCharacter_iff.mp (hF i)))
    (fun i => (contDiff_ungauge k (F i)).continuous)

/-- Taking the periodic-gauge Fourier coefficients is a real-linear injection on
any subspace of smooth Bloch vectors. -/
def blochVectorFourierMap {P : ℝ} (hP : P ≠ 0) (k : X) (S : Submodule ℝ (Vector A))
    (hS : ∀ F ∈ S, ∀ i, F i ∈ blochSpace P (coordinateCharacter P k)) : S →ₗ[ℝ] CellL2 where
  toFun F := blochVectorCoefficients hP k (hS F F.property)
  map_add' F G := by
    have h : periodicGauge k (underlying ((F + G : S) : Vector A)) =
        periodicGauge k (underlying F) + periodicGauge k (underlying G) := by
      funext i x
      exact add_div _ _ _
    unfold blochVectorCoefficients
    convert coefficients_add hP
      (periodicGauge_periodic (fun i => mem_blochSpace_coordinateCharacter_iff.mp (hS F F.property i)))
      (fun i => (contDiff_ungauge k ((F : Vector A) i)).continuous)
      (periodicGauge_periodic (fun i => mem_blochSpace_coordinateCharacter_iff.mp (hS G G.property i)))
      (fun i => (contDiff_ungauge k ((G : Vector A) i)).continuous) using 2
  map_smul' a F := by
    have h : periodicGauge k (underlying ((a • F : S) : Vector A)) =
        (a : ℂ) • periodicGauge k (underlying F) := by
      funext i x
      change (a • ((F : Vector A) i).val x) / Bloch.phase k x =
        (a : ℂ) * (((F : Vector A) i).val x / Bloch.phase k x)
      rw [Complex.real_smul, mul_div_assoc]
    unfold blochVectorCoefficients
    change _ = (a : ℂ) • (blochVectorCoefficients hP k (hS F F.property) : CellL2)
    convert coefficients_smul hP (a : ℂ)
      (periodicGauge_periodic (fun i => mem_blochSpace_coordinateCharacter_iff.mp (hS F F.property i)))
      (fun i => (contDiff_ungauge k ((F : Vector A) i)).continuous) using 2

theorem blochVectorFourierMap_injective {P : ℝ} (hP : P ≠ 0) (k : X)
    (S : Submodule ℝ (Vector A))
    (hS : ∀ F ∈ S, ∀ i, F i ∈ blochSpace P (coordinateCharacter P k)) :
    Function.Injective (blochVectorFourierMap hP k S hS) := by
  intro F G he
  have hh := coefficients_injective hP _ _ _ _
    (show blochVectorCoefficients hP k (hS F F.property) =
      blochVectorCoefficients hP k (hS G G.property) from he)
  apply Subtype.ext
  funext i
  apply Subtype.ext
  simpa only [periodicGauge, underlying, Bloch.gauge_ungauge] using
    congrArg (Bloch.gauge k) (congrFun hh i)

set_option maxRecDepth 2000 in
theorem blochVectorCoefficients_mem_cellElectricEigenspace {P : ℝ} (hP : P ≠ 0)
    (k : X) (b : Axis → X →ᵇ ℝ)
    (hb : ∀ i, Bloch.Periodic P (fun x => (b i x : ℂ))) {z : ℝ} (hz : z ≠ 0)
    {B C : A} {l : Vector ℝ}
    (hD : ∀ i x, (dielectric B C l i).val x = (z : ℂ) * (b i x : ℂ))
    {F : Vector A} (hF : ∀ i, F i ∈ blochSpace P (coordinateCharacter P k))
    (heq : curlCurl calculus F = mulD B C l F) :
    blochVectorCoefficients hP k hF ∈
      cellElectricEigenspace (2 * Real.pi / P) k (diagonalMaterial hP b hb) (z : ℂ) := by
  let U := periodicGauge k (underlying F)
  have hp : ∀ i, Bloch.Periodic P (U i) := periodicGauge_periodic
    (fun i => mem_blochSpace_coordinateCharacter_iff.mp (hF i))
  have hc : ∀ i, ContDiff ℝ 2 (U i) := fun i =>
    (contDiff_ungauge k (F i)).of_le (WithTop.coe_le_coe.mpr le_top)
  let V := Bloch.covCurl k U
  have hVp : ∀ i, Bloch.Periodic P (V i) := Bloch.periodic_covCurl hp k
  have hV : periodicGauge k (underlying (Separation.curl calculus F)) = V := by
    rw [underlying_curl]
    exact periodicGauge_curl (fun i => smooth_le (F i))
  have hVc : ∀ i, ContDiff ℝ 2 (V i) := by
    rw [← hV]
    exact periodicGauge_contDiff (fun i => smooth_le (Separation.curl calculus F i))
  have hVV : periodicGauge k (underlying (curlCurl calculus F)) = Bloch.covCurl k V := by
    rw [curlCurl, underlying_curl (Separation.curl calculus F),
      periodicGauge_curl (F := underlying (Separation.curl calculus F))
      (fun i => smooth_le (Separation.curl calculus F i)), hV]
  let W : Bloch.VectorField := fun i x => (b i x : ℂ) * U i x
  have hW : Bloch.covCurl k V = (z : ℂ) • W := by
    rw [← hVV, heq]
    funext i x
    change ((dielectric B C l i).val x * (F i).val x) / Bloch.phase k x =
      (z : ℂ) * ((b i x : ℂ) * ((F i).val x / Bloch.phase k x))
    rw [hD, mul_div_assoc, mul_assoc]
  have hWp : ∀ i, Bloch.Periodic P (W i) := fun i n x =>
    congrArg₂ (· * ·) (hb i n x) (hp i n x)
  have hWc : ∀ i, Continuous (W i) := fun i =>
    (Complex.continuous_ofReal.comp (b i).continuous).mul (hc i).continuous
  let e := blochVectorCoefficients hP k hF
  let v := cellCoefficients hP hVp (fun i => (hVc i).continuous)
  have h₁ : CellCurl (2 * Real.pi / P) k e v := cellCurl_covCurl hP hp hc k
  have h₂ := cellCurl_covCurl hP hVp hVc k
  have houtput : cellCoefficients (F := Bloch.covCurl k V) hP (Bloch.periodic_covCurl hVp k)
      (fun i => (Bloch.contDiff_covCurl k hVc i).continuous) =
        (z : ℂ) • diagonalMaterial hP b hb e := by
    have hd : diagonalMaterial hP b hb (cellCoefficients (F := U) hP hp (fun i => (hc i).continuous)) =
        cellCoefficients hP hWp hWc := by
      unfold cellCoefficients
      exact diagonalMaterial_cellVector (U := U) hP b hb hp (fun i => (hc i).continuous)
    change _ = (z : ℂ) • diagonalMaterial hP b hb
      (cellCoefficients (F := U) hP hp (fun i => (hc i).continuous))
    rw [hd]
    rw [← coefficients_smul hP (z : ℂ) hWp hWc]
    exact coefficients_congr hP _ _ _ _ hW
  rw [houtput] at h₂
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz
  apply mem_cellElectricEigenspace_iff.mpr
  refine ⟨(z : ℂ)⁻¹ • v, ?_, ?_⟩
  · simpa only [inv_smul_smul₀ hzC] using h₂.smul ((z : ℂ)⁻¹)
  · simpa only [smul_inv_smul₀ hzC] using h₁

/-- Real-linear embedding into the Fourier electric cell eigenspace. -/
def smoothElectricEmbedding {P : ℝ} (hP : P ≠ 0) (k : X)
    (b : Axis → X →ᵇ ℝ) (hb : ∀ i, Bloch.Periodic P (fun x => (b i x : ℂ)))
    {z : ℝ} (hz : z ≠ 0) {B C : A} {l : Vector ℝ}
    (hD : ∀ i x, (dielectric B C l i).val x = (z : ℂ) * (b i x : ℂ))
    (S : Submodule ℝ (Vector A))
    (hS : ∀ F ∈ S, ∀ i, F i ∈ blochSpace P (coordinateCharacter P k))
    (hEq : ∀ F ∈ S, curlCurl calculus F = mulD B C l F) :
    S →ₗ[ℝ] cellElectricEigenspace (2 * Real.pi / P) k (diagonalMaterial hP b hb) (z : ℂ) where
  toFun F := ⟨blochVectorFourierMap hP k S hS F,
    blochVectorCoefficients_mem_cellElectricEigenspace hP k b hb hz hD
      (hS F F.property) (hEq F F.property)⟩
  map_add' F G := Subtype.ext ((blochVectorFourierMap hP k S hS).map_add F G)
  map_smul' a F := Subtype.ext ((blochVectorFourierMap hP k S hS).map_smul a F)

theorem smoothElectricEmbedding_injective {P : ℝ} (hP : P ≠ 0) (k : X)
    (b : Axis → X →ᵇ ℝ) (hb : ∀ i, Bloch.Periodic P (fun x => (b i x : ℂ)))
    {z : ℝ} (hz : z ≠ 0) {B C : A} {l : Vector ℝ}
    (hD : ∀ i x, (dielectric B C l i).val x = (z : ℂ) * (b i x : ℂ))
    (S : Submodule ℝ (Vector A))
    (hS : ∀ F ∈ S, ∀ i, F i ∈ blochSpace P (coordinateCharacter P k))
    (hEq : ∀ F ∈ S, curlCurl calculus F = mulD B C l F) :
    Function.Injective (smoothElectricEmbedding hP k b hb hz hD S hS hEq) := by
  intro F G h
  exact blochVectorFourierMap_injective hP k S hS (congrArg Subtype.val h)

private theorem diagonal_coercive {P : ℝ} (hP : P ≠ 0) (b : Axis → X →ᵇ ℝ)
    (hb : ∀ i, Bloch.Periodic P (fun x => (b i x : ℂ)))
    {m : ℝ} (hlower : ∀ i x, m ≤ b i x) (u : CellL2) :
    m * ‖u‖ ^ 2 ≤ (inner ℂ u (diagonalMaterial hP b hb u)).re := by
  let v := cellFourier u
  let w := cellFourier (diagonalMaterial hP b hb u)
  rw [← cellFourier.inner_map_map u (diagonalMaterial hP b hb u), ← cellFourier.norm_map u,
    ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  change m * (inner ℂ v v).re ≤ (inner ℂ v w).re
  rw [L2.inner_def, L2.inner_def]
  change m * RCLike.re (∫ q, inner ℂ (v q) (v q)) ≤
    RCLike.re (∫ q, inner ℂ (v q) (w q))
  have h₁ := L2.integrable_inner (𝕜 := ℂ) v v
  have h₂ := L2.integrable_inner (𝕜 := ℂ) v w
  rw [← integral_re h₁, ← integral_re h₂, ← integral_const_mul]
  apply integral_mono_ae (h₁.re.const_mul _) h₂.re
  filter_upwards [diagonalMaterial_ae hP b hb u] with q hq
  obtain ⟨x, rfl⟩ := cellProjection_surjective hP q
  change m * (inner ℂ (v _) (v _)).re ≤ (inner ℂ (v _) (w _)).re
  simp only [PiLp.inner_apply, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change m * (inner ℂ (v (cellProjection P x) i) (v (cellProjection P x) i)).re ≤
    (inner ℂ (v (cellProjection P x) i) (w (cellProjection P x) i)).re
  rw [show w (cellProjection P x) i = _ from hq i, materialOnTorus_projection]
  change m * (inner ℂ (v (cellProjection P x) i) (v (cellProjection P x) i)).re ≤
    (inner ℂ (v (cellProjection P x) i) ((b i x : ℂ) • v (cellProjection P x) i)).re
  rw [inner_smul_right, Complex.re_ofReal_mul]
  change m * RCLike.re (inner ℂ (v (cellProjection P x) i) (v (cellProjection P x) i)) ≤
    b i x * RCLike.re (inner ℂ (v (cellProjection P x) i) (v (cellProjection P x) i))
  exact mul_le_mul_of_nonneg_right (hlower i x) (inner_self_nonneg (𝕜 := ℂ))

/-- A smooth solution subspace at a positive energy in a coercive diagonal
material is finite dimensional over the reals. -/
theorem finiteDimensional_smoothElectric {P : ℝ} (hP : 0 < P) (k : X)
    (b : Axis → X →ᵇ ℝ) (hb : ∀ i, Bloch.Periodic P (fun x => (b i x : ℂ)))
    {m z : ℝ} (hm : 0 < m) (hlower : ∀ i x, m ≤ b i x) (hz : 0 < z)
    {B C : A} {l : Vector ℝ}
    (hD : ∀ i x, (dielectric B C l i).val x = (z : ℂ) * (b i x : ℂ))
    (S : Submodule ℝ (Vector A))
    (hS : ∀ F ∈ S, ∀ i, F i ∈ blochSpace P (coordinateCharacter P k))
    (hEq : ∀ F ∈ S, curlCurl calculus F = mulD B C l F) :
    FiniteDimensional ℝ S := by
  let D := diagonalMaterial hP.ne' b hb
  let Q := cellElectricEigenspace (2 * Real.pi / P) k D (z : ℂ)
  have ha : 0 < 2 * Real.pi / P := div_pos (mul_pos (by norm_num) Real.pi_pos) hP
  letI : FiniteDimensional ℂ Q :=
    (finiteDimensional_cellElectricEigenspace ha k D hm (diagonal_coercive hP.ne' b hb hlower) hz
      (R := ‖D‖ ^ 2 / m * z + 1) (lt_add_one _)).1
  letI : FiniteDimensional ℝ Q := FiniteDimensional.trans ℝ ℂ Q
  exact FiniteDimensional.of_injective (smoothElectricEmbedding hP.ne' k b hb hz.ne' hD S hS hEq)
    (smoothElectricEmbedding_injective hP.ne' k b hb hz.ne' hD S hS hEq)

private theorem covCurl_smooth (k : X) {U : Bloch.VectorField}
    (hc : ∀ i, ContDiff ℝ ∞ (U i)) (i : Axis) : ContDiff ℝ ∞ (Bloch.covCurl k U i) := by
  have hD (j l : Axis) : ContDiff ℝ ∞ (Bloch.covD k j (U l)) := by
    have hd : ContDiff ℝ ∞ (Bloch.partialD j (U l)) :=
      ((hc l).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact hd.add (contDiff_const.mul (hc l))
  fin_cases i <;> exact (hD _ _).sub (hD _ _)

private theorem cellCurl_output_unique {a : ℝ} {k : X} {u v w : CellL2}
    (hv : CellCurl a k u v) (hw : CellCurl a k u w) : v = w := by
  apply lp.ext
  funext n
  exact (hv n).symm.trans (hw n)

/-- A smooth periodic electric representative of a Fourier eigenspace element
satisfies the classical covariant curl--curl equation pointwise. The magnetic
field is supplied by the eigenspace definition and needs no smoothness
hypothesis. -/
theorem covCurl_covCurl_of_cellElectricEigenspace {P : ℝ} (hP : P ≠ 0) (k : X)
    (b : Axis → X →ᵇ ℝ) (hb : ∀ i, Bloch.Periodic P (fun x => (b i x : ℂ)))
    (z : ℝ) {U : Bloch.VectorField}
    (hp : ∀ i, Bloch.Periodic P (U i)) (hc : ∀ i, ContDiff ℝ ∞ (U i))
    (he : cellCoefficients hP hp (fun i => (hc i).continuous) ∈
      cellElectricEigenspace (2 * Real.pi / P) k (diagonalMaterial hP b hb) (z : ℂ)) :
    Bloch.covCurl k (Bloch.covCurl k U) = fun i x => (z : ℂ) * ((b i x : ℂ) * U i x) := by
  obtain ⟨H, hH, hE⟩ := mem_cellElectricEigenspace_iff.mp he
  let V := Bloch.covCurl k U
  have hVp : ∀ i, Bloch.Periodic P (V i) := Bloch.periodic_covCurl hp k
  have hUc : ∀ i, ContDiff ℝ 2 (U i) := fun i =>
    (hc i).of_le (WithTop.coe_le_coe.mpr le_top)
  have hVc : ∀ i, ContDiff ℝ 2 (V i) := fun i =>
    (covCurl_smooth k hc i).of_le (WithTop.coe_le_coe.mpr le_top)
  have hV := cellCurl_covCurl hP hp hUc k
  have hv : cellCoefficients hP hVp (fun i => (hVc i).continuous) = (z : ℂ) • H :=
    cellCurl_output_unique hV hE
  have hV₂ := cellCurl_covCurl hP hVp hVc k
  have hctrl := hH.smul (z : ℂ)
  rw [← hv] at hctrl
  have hEq := cellCurl_output_unique hV₂ hctrl
  let W : Bloch.VectorField := fun i x => (b i x : ℂ) * U i x
  have hWp : ∀ i, Bloch.Periodic P (W i) := fun i n x =>
    congrArg₂ (· * ·) (hb i n x) (hp i n x)
  have hWc : ∀ i, Continuous (W i) := fun i =>
    (Complex.continuous_ofReal.comp (b i).continuous).mul (hc i).continuous
  have hmat :
      diagonalMaterial hP b hb (cellCoefficients hP hp (fun i => (hc i).continuous)) =
        cellCoefficients hP hWp hWc := by
    unfold cellCoefficients
    exact diagonalMaterial_cellVector (U := U) hP b hb hp (fun i => (hc i).continuous)
  rw [hmat, ← coefficients_smul hP (z : ℂ) hWp hWc] at hEq
  exact coefficients_injective hP _ _ _ _ hEq

/-- A smooth periodic electric representative of a cell eigenmode yields a
smooth physical electric solution by restoring the Bloch phase. -/
theorem exists_smooth_of_cellElectricEigenspace {P : ℝ} (hP : P ≠ 0) (k : X)
    (b : Axis → X →ᵇ ℝ) (hb : ∀ i, Bloch.Periodic P (fun x => (b i x : ℂ)))
    (z : ℝ) {B C : A} {l : Vector ℝ}
    (hD : ∀ i x, (dielectric B C l i).val x = (z : ℂ) * (b i x : ℂ))
    {U : Bloch.VectorField} (hp : ∀ i, Bloch.Periodic P (U i)) (hc : ∀ i, ContDiff ℝ ∞ (U i))
    (he : cellCoefficients hP hp (fun i => (hc i).continuous) ∈
      cellElectricEigenspace (2 * Real.pi / P) k (diagonalMaterial hP b hb) (z : ℂ)) :
    ∃ (F : Vector A) (hF : ∀ i, F i ∈ blochSpace P (coordinateCharacter P k)),
      curlCurl calculus F = mulD B C l F ∧
      blochVectorCoefficients hP k hF = cellCoefficients hP hp (fun i => (hc i).continuous) := by
  let F : Vector A := fun i => ⟨Bloch.gauge k (U i), (Bloch.contDiff_phase k).mul (hc i)⟩
  have hF : ∀ i, F i ∈ blochSpace P (coordinateCharacter P k) := fun i =>
    mem_blochSpace_coordinateCharacter_iff.mpr ((Bloch.quasiperiodic_gauge_iff P k (U i)).mpr (hp i))
  refine ⟨F, hF, ?_, ?_⟩
  · have hUc : ∀ i, ContDiff ℝ 2 (U i) := fun i =>
      (hc i).of_le (WithTop.coe_le_coe.mpr le_top)
    have hphysical : underlying (curlCurl calculus F) =
        Bloch.vectorGauge k (Bloch.covCurl k (Bloch.covCurl k U)) := by
      simp only [curlCurl, underlying_curl]
      exact Bloch.curlCurl_gauge k hUc
    rw [covCurl_covCurl_of_cellElectricEigenspace hP k b hb z hp hc he] at hphysical
    funext i
    apply Subtype.ext
    funext x
    have h := congrFun (congrFun hphysical i) x
    change (curlCurl calculus F i).val x =
      Bloch.phase k x * ((z : ℂ) * ((b i x : ℂ) * U i x)) at h
    change (curlCurl calculus F i).val x =
      (dielectric B C l i).val x * (Bloch.phase k x * U i x)
    rw [h, hD]
    ring
  · unfold blochVectorCoefficients
    apply coefficients_congr
    funext i
    exact Bloch.ungauge_gauge k (U i)

end Maxwell.Separation.Smooth
