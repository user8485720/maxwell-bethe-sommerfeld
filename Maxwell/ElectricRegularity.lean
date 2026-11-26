import Maxwell.DiagonalMaterial
import Maxwell.FiberModes

/-! # Electric regularity from the weak cell equations -/

noncomputable section
namespace Maxwell.Fiber

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace BoundedContinuousFunction

local instance electricRegularityMeasureSpaceUnitAddCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance electricRegularityHaarUnitAddCircle : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000

/-- The coordinate derivative weights in fractional cell coordinates. -/
def CellH1 (u : CellL2) : Prop :=
  ∀ j : Axis, Summable (fun n : Lattice => (n j : ℝ)^2 * ‖u n‖^2)

private def preserveTorusAdd (s : Bloch.BrillouinTorus) :
    MeasurePreserving (fun q => q + s) (volume : Measure Bloch.BrillouinTorus) volume :=
  measurePreserving_add_right _ _

private def torusTranslate (s : Bloch.BrillouinTorus) : CellTorusL2 →ₗᵢ[ℂ] CellTorusL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun q => q + s) (preserveTorusAdd s)

/-- Translation in the fractional coordinates of the cell. -/
def cellTranslate (s : Bloch.BrillouinTorus) : CellL2 →L[ℂ] CellL2 :=
  cellFourier.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((torusTranslate s).toContinuousLinearMap.comp cellFourier.toLinearIsometry.toContinuousLinearMap)

theorem norm_cellTranslate (s : Bloch.BrillouinTorus) (u : CellL2) :
    ‖cellTranslate s u‖ = ‖u‖ := by
  change ‖cellFourier.symm (torusTranslate s (cellFourier u))‖ = _
  rw [cellFourier.symm.norm_map, (torusTranslate s).norm_map, cellFourier.norm_map]

theorem cellTranslate_ae (s : Bloch.BrillouinTorus) (u : CellL2) :
    ∀ᵐ q ∂volume, cellFourier (cellTranslate s u) q = cellFourier u (q + s) := by
  rw [show cellFourier (cellTranslate s u) = torusTranslate s (cellFourier u) from
    cellFourier.apply_symm_apply _]
  exact Lp.coeFn_compMeasurePreserving _ (preserveTorusAdd s)

private theorem mFourier_add_argument (n : Lattice) (q s : Bloch.BrillouinTorus) :
    UnitAddTorus.mFourier n (q + s) = UnitAddTorus.mFourier n q * UnitAddTorus.mFourier n s := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply,
    zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

theorem cellTranslate_apply (s : Bloch.BrillouinTorus) (u : CellL2) (n : Lattice) :
    cellTranslate s u n = UnitAddTorus.mFourier n s • u n := by
  apply PiLp.ext
  intro i
  change cellFourier.symm (torusTranslate s (cellFourier u)) n i =
    UnitAddTorus.mFourier n s * u n i
  rw [cellFourier_symm_apply]
  have hu := cellFourier_symm_apply (cellFourier u) n i
  rw [cellFourier.symm_apply_apply] at hu
  rw [hu]
  let w := UnitAddTorus.mFourier (-n)
  let z := UnitAddTorus.mFourier n s
  let f := cellFourier u
  change (∫ q, w q * torusTranslate s f q i) = z * (∫ q, w q * f q i)
  rw [← integral_const_mul, ← integral_add_right_eq_self (fun q => z * (w q * f q i)) s]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving f (preserveTorusAdd s)] with q hq
  change torusTranslate s f q = f (q + s) at hq
  rw [hq, show w (q + s) = w q * w s from mFourier_add_argument (-n) q s]
  have hzw : z * w s = 1 := by
    dsimp only [z, w]
    rw [← UnitAddTorus.mFourier_add, add_neg_cancel, UnitAddTorus.mFourier_zero]
    rfl
  calc
    _ = (z * w s) * (w q * f (q + s) i) := by rw [hzw, one_mul]
    _ = _ := by ring

/-- Translation by `t` in one fractional cell coordinate. -/
def cellOffset (j : Axis) (t : ℝ) : Bloch.BrillouinTorus :=
  fun i => ((t • Bloch.axisVector j : Bloch.Space) i : UnitAddCircle)

private theorem mFourier_cellOffset (j : Axis) (t : ℝ) (n : Lattice) :
    UnitAddTorus.mFourier n (cellOffset j t) =
      Complex.exp ((t : ℂ) * (2 * Real.pi * (n j : ℝ) : ℝ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single j]
  · simp only [cellOffset, Pi.smul_apply, smul_eq_mul, Bloch.axisVector, Pi.single_eq_same,
      mul_one, fourier_coe_apply, Complex.ofReal_one, div_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_intCast]
    congr 1
    ring
  · intro i _ hi
    simp [cellOffset, Bloch.axisVector, Pi.single_eq_of_ne hi]
  · simp

/-- Difference quotients are bounded operators separately at each nonzero step. -/
def cellDifference (j : Axis) (t : ℝ) : CellL2 →L[ℂ] CellL2 :=
  ((t : ℂ)⁻¹) • (cellTranslate (cellOffset j t) - ContinuousLinearMap.id ℂ CellL2)

def cellDifferenceSymbol (j : Axis) (t : ℝ) (n : Lattice) : ℂ :=
  (t : ℂ)⁻¹ * (Complex.exp ((t : ℂ) * (2 * Real.pi * (n j : ℝ) : ℝ) * Complex.I) - 1)

theorem cellDifference_apply (j : Axis) (t : ℝ) (u : CellL2) (n : Lattice) :
    cellDifference j t u n = cellDifferenceSymbol j t n • u n := by
  change (t : ℂ)⁻¹ • (cellTranslate (cellOffset j t) u n - u n) = _
  rw [cellTranslate_apply, mFourier_cellOffset]
  let z := Complex.exp ((t : ℂ) * (2 * Real.pi * (n j : ℝ) : ℝ) * Complex.I)
  change (t : ℂ)⁻¹ • (z • u n - u n) = ((t : ℂ)⁻¹ * (z - 1)) • u n
  rw [← smul_smul, sub_smul, one_smul]

protected theorem CellCurl.cellDifference {a : ℝ} {k : Wave} {u c : CellL2}
    (h : CellCurl a k u c) (j : Axis) (t : ℝ) :
    CellCurl a k (cellDifference j t u) (cellDifference j t c) := by
  intro n
  rw [cellDifference_apply, cellDifference_apply]
  change curlL (wave a k n) (cellDifferenceSymbol j t n • u n) = cellDifferenceSymbol j t n • c n
  rw [map_smul]
  exact congrArg (cellDifferenceSymbol j t n • ·) (h n)

theorem norm_cellDifferenceSymbol_le (j : Axis) {t : ℝ} (ht : t ≠ 0) (n : Lattice) :
    ‖cellDifferenceSymbol j t n‖ ≤ 4 * Real.pi * |(n j : ℝ)| := by
  let z := (t : ℂ) * (2 * Real.pi * (n j : ℝ) : ℝ) * Complex.I
  have hzre : z.re = 0 := by simp [z, Complex.mul_re, Complex.mul_im]
  have hsmall : ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := by
    by_cases hz : ‖z‖ ≤ 1
    · exact Complex.norm_exp_sub_one_le hz
    · have hnorm : ‖Complex.exp z‖ = 1 := by rw [Complex.norm_exp, hzre, Real.exp_zero]
      linarith [norm_sub_le (Complex.exp z) 1, norm_one (α := ℂ)]
  change ‖(t : ℂ)⁻¹ * (Complex.exp z - 1)‖ ≤ _
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr (abs_nonneg t))).trans
  have ht' : 0 < |t| := abs_pos.mpr ht
  have hz : ‖z‖ = |t| * (2 * Real.pi * |(n j : ℝ)|) := by
    simp [z, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le,
      mul_assoc]
  rw [hz, show 2 * (|t| * (2 * Real.pi * |(n j : ℝ)|)) =
    |t| * (4 * Real.pi * |(n j : ℝ)|) by ring, ← mul_assoc, inv_mul_cancel₀ ht'.ne', one_mul]

theorem tendsto_cellDifferenceSymbol (j : Axis) (n : Lattice) :
    Tendsto (fun t => cellDifferenceSymbol j t n) (𝓝[≠] (0 : ℝ))
      (𝓝 ((2 * Real.pi * (n j : ℝ) : ℝ) * Complex.I)) := by
  let w : ℂ := (2 * Real.pi * (n j : ℝ) : ℝ) * Complex.I
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have h := (hid.mul_const w).cexp
  have h' : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * w)) w 0 := by
    simpa using h
  simpa [cellDifferenceSymbol, w, mul_assoc, Complex.real_smul, Complex.ofReal_inv] using
    h'.tendsto_slope_zero

private theorem modeNormSquaredSum (u : CellL2) :
    HasSum (fun n => ‖u n‖ ^ 2) (‖u‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) u

private theorem norm_le_mul_of_modes {u v : CellL2} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n, ‖u n‖ ≤ B * ‖v n‖) : ‖u‖ ≤ B * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp
  rw [mul_pow, ← (modeNormSquaredSum u).tsum_eq, ← (modeNormSquaredSum v).tsum_eq, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun n => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h n) 2)
    (modeNormSquaredSum u).summable ((modeNormSquaredSum v).summable.mul_left _)

private theorem abs_mode_coordinate_le {a : ℝ} (ha : 0 < a) (k : Wave) (j : Axis) (n : Lattice) :
    |(n j : ℝ)| ≤ ((1 + |k j|) / a) * Real.sqrt (1 + energy (wave a k n)) := by
  let q := wave a k n
  let R := Real.sqrt (1 + energy q)
  have hq : 0 ≤ energy q := energy_nonneg q
  have hR : R ^ 2 = 1 + energy q := Real.sq_sqrt (by linarith)
  have hR1 : 1 ≤ R := by
    apply (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp
    linarith
  have hcoord : |q j| ≤ R := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, hR]
    have he : q j ^ 2 ≤ energy q :=
      Finset.single_le_sum (s := Finset.univ) (f := fun i => q i ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    linarith
  change |(n j : ℝ)| ≤ ((1 + |k j|) / a) * R
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ ha).mpr
  calc
    _ = |q j - k j| := by
      rw [show q j - k j = a * (n j : ℝ) by simp [q, wave], abs_mul, abs_of_pos ha, mul_comm a]
    _ ≤ |q j| + |k j| := abs_sub _ _
    _ ≤ R + |k j| * R :=
      add_le_add hcoord (le_mul_of_one_le_right (abs_nonneg _) hR1)
    _ = (1 + |k j|) * R := by ring

private theorem diff_bound_transverse {a : ℝ} (ha : 0 < a) {k : Wave} {u d : CellL2}
    (hu : TransverseCurl a k u d) (j : Axis) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, t ≠ 0 → ‖cellDifference j t u‖ ≤ B := by
  obtain ⟨v, hv, _⟩ := transverse_lift hu
  let B : ℝ := (4 * Real.pi) * ((1 + |k j|) / a)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B * ‖v‖, mul_nonneg hB (norm_nonneg _), fun t ht => norm_le_mul_of_modes hB ?_⟩
  intro n
  let R := Real.sqrt (1 + energy (wave a k n))
  have hR : 0 < R := Real.sqrt_pos.2 (by linarith [energy_nonneg (wave a k n)])
  rw [cellDifference_apply, norm_smul, ← hv, diagonal_apply, norm_smul]
  have ht' : ‖cellDifferenceSymbol j t n‖ ≤ B * R := calc
    _ ≤ _ := norm_cellDifferenceSymbol_le j ht n
    _ ≤ (4 * Real.pi) * (((1 + |k j|) / a) * R) :=
      mul_le_mul_of_nonneg_left (abs_mode_coordinate_le ha k j n) (by positivity)
    _ = _ := by dsimp only [B]; ring
  change ‖cellDifferenceSymbol j t n‖ * (‖((R⁻¹ : ℝ) : ℂ)‖ * ‖v n‖) ≤ B * ‖v n‖
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc
    _ ≤ (B * R) * R⁻¹ := mul_le_mul_of_nonneg_right ht' (inv_nonneg.mpr hR.le)
    _ = B := by rw [mul_assoc, mul_inv_cancel₀ hR.ne', mul_one]

theorem cellH1_of_diff_bound (u : CellL2)
    (h : ∀ j : Axis, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, t ≠ 0 → ‖cellDifference j t u‖ ≤ B) :
    CellH1 u := by
  intro j
  obtain ⟨B, _, hB⟩ := h j
  have hpi : 0 < (2 * Real.pi)^2 := by positivity
  apply summable_of_sum_le (c := B^2 / (2 * Real.pi)^2) (fun _ => by positivity)
  intro s
  apply (le_div_iff₀ hpi).mpr
  have ht (n : Lattice) :
      Tendsto (fun t => ‖cellDifference j t u n‖ ^ 2) (𝓝[≠] (0 : ℝ))
        (𝓝 ((2 * Real.pi)^2 * ((n j : ℝ)^2 * ‖u n‖^2))) := by
    have hlim := ((tendsto_cellDifferenceSymbol j n).smul
      (tendsto_const_nhds (x := u n))).norm.pow 2
    simp only [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs] at hlim
    simpa only [cellDifference_apply, norm_smul, mul_pow, mul_assoc] using hlim
  have hsum := tendsto_finset_sum (s := s) (fun n _ => ht n)
  have hb : ∑ n ∈ s, (2 * Real.pi)^2 * ((n j : ℝ)^2 * ‖u n‖^2) ≤ B^2 := by
    apply le_of_tendsto hsum
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with t ht'
    have ht₂ : t ≠ 0 := ht'
    have hs := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (cellDifference j t u) s
    norm_num at hs
    exact hs.trans (pow_le_pow_left₀ (norm_nonneg _) (hB t ht₂) 2)
  rwa [← Finset.mul_sum, mul_comm] at hb

private theorem coerced_projection_bound {m M : ℝ} (hm : 0 < m)
    (A : CellL2 →L[ℂ] CellL2) (hA : ∀ u, m * ‖u‖^2 ≤ (inner ℂ u (A u)).re)
    (x y r w : CellL2) (hzero : inner ℂ x w = 0) (hAx : A x = w - (A y + r))
    (hM : ‖A‖ * ‖y‖ + ‖r‖ ≤ M) :
    ‖x‖ ≤ M / m := by
  have hM₀ : 0 ≤ M := (by positivity : 0 ≤ ‖A‖ * ‖y‖ + ‖r‖).trans hM
  have hc : m * ‖x‖^2 ≤ ‖x‖ * M := calc
    _ ≤ (inner ℂ x (A x)).re := hA x
    _ = -(inner ℂ x (A y + r)).re := by
      rw [hAx, inner_sub_right, hzero, zero_sub, Complex.neg_re]
    _ ≤ ‖inner ℂ x (A y + r)‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    _ ≤ ‖x‖ * ‖A y + r‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * M := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      ((add_le_add_left (A.le_opNorm y) _).trans hM)) (norm_nonneg _)
  by_cases hx : ‖x‖ = 0
  · rw [hx]
    exact div_nonneg hM₀ hm.le
  · apply (le_div_iff₀ hm).mpr
    refine le_of_mul_le_mul_left ?_ ((norm_nonneg x).lt_of_ne' hx)
    nlinarith only [hc]

/-- A forcing term with bounded difference quotients preserves the electric
Sobolev gain for weak cell curl graphs. -/
theorem cellH1_of_inhomogeneousCellCurl_commutator {a : ℝ} (ha : 0 < a) (k : Wave)
    (A : CellL2 →L[ℂ] CellL2) {m C : ℝ} (hm : 0 < m) (hC : 0 ≤ C)
    (hA : ∀ u, m * ‖u‖^2 ≤ (inner ℂ u (A u)).re)
    (hcomm : ∀ (j : Axis) (t : ℝ), t ≠ 0 → ∀ u : CellL2,
      ‖cellDifference j t (A u) - A (cellDifference j t u)‖ ≤ C * ‖u‖)
    {H E d F : CellL2} (hH : CellCurl a k H (A E + F)) (hE : CellCurl a k E d)
    (hF : ∀ j : Axis, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, t ≠ 0 → ‖cellDifference j t F‖ ≤ B) :
    CellH1 E ∧ CellH1 ((curlKernel a k).starProjection E) := by
  let K := curlKernel a k
  let P := K.starProjection E
  let S := Kᗮ.starProjection E
  have hsplit : E = P + S := by
    simp only [P, S, Submodule.starProjection_orthogonal_val, add_sub_cancel]
  have hP : CellCurl a k P 0 := mem_curlKernel.mp (K.starProjection_apply_mem E)
  have hS := hE.transverse_project
  have hbounds (j : Axis) : ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ t : ℝ, t ≠ 0 →
      ‖cellDifference j t P‖ ≤ B ∧ ‖cellDifference j t S‖ ≤ D := by
    obtain ⟨D, hD, hD'⟩ := diff_bound_transverse ha hS j
    obtain ⟨DF, hDF, hDF'⟩ := hF j
    let B := (‖A‖ * D + (C * ‖E‖ + DF)) / m
    refine ⟨B, D, by dsimp only [B]; positivity, hD, fun t ht => ⟨?_, hD' t ht⟩⟩
    let Q := cellDifference j t
    let x := Q P
    let y := Q S
    let r := (Q (A E) - A (Q E)) + Q F
    have hx : x ∈ K := mem_curlKernel.mpr (by simpa only [map_zero] using hP.cellDifference j t)
    have hz : inner ℂ x (Q (A E + F)) = 0 :=
      Submodule.inner_right_of_mem_orthogonal hx (hH.cellDifference j t).range_orthogonal
    have heq : Q E = x + y := by rw [← map_add, ← hsplit]
    have hAx : A x = Q (A E + F) - (A y + r) := by
      dsimp only [r]
      rw [heq, map_add A, map_add Q]
      abel
    apply coerced_projection_bound hm A hA x y r (Q (A E + F)) hz hAx
    refine add_le_add (mul_le_mul_of_nonneg_left (hD' t ht) (norm_nonneg A)) ?_
    exact (norm_add_le _ _).trans (add_le_add (hcomm j t ht E) (hDF' t ht))
  constructor
  · apply cellH1_of_diff_bound
    intro j
    obtain ⟨B, D, hB, hD, hb⟩ := hbounds j
    refine ⟨B + D, add_nonneg hB hD, fun t ht => ?_⟩
    rw [hsplit, map_add]
    exact (norm_add_le _ _).trans (add_le_add (hb t ht).1 (hb t ht).2)
  · apply cellH1_of_diff_bound
    intro j
    obtain ⟨B, D, hB, hD, hb⟩ := hbounds j
    exact ⟨B, hB, fun t ht => (hb t ht).1⟩

/-- A coercive material with bounded translation commutators gives one
fractional-coordinate Sobolev derivative of both the full electric field and
its curl-free component. The hypotheses contain only weak cell curl graphs. -/
theorem cellH1_of_cellCurl_commutator {a : ℝ} (ha : 0 < a) (k : Wave)
    (A : CellL2 →L[ℂ] CellL2) {m C : ℝ} (hm : 0 < m) (hC : 0 ≤ C)
    (hA : ∀ u, m * ‖u‖^2 ≤ (inner ℂ u (A u)).re)
    (hcomm : ∀ (j : Axis) (t : ℝ), t ≠ 0 → ∀ u : CellL2,
      ‖cellDifference j t (A u) - A (cellDifference j t u)‖ ≤ C * ‖u‖)
    {H E d : CellL2} (hH : CellCurl a k H (A E)) (hE : CellCurl a k E d) :
    CellH1 E ∧ CellH1 ((curlKernel a k).starProjection E) :=
  cellH1_of_inhomogeneousCellCurl_commutator ha k A hm hC hA hcomm
    (F := 0) (by simpa only [add_zero] using hH) hE
    (fun _ => ⟨0, le_rfl, fun _ _ => by simp only [map_zero, norm_zero, le_refl]⟩)

private theorem projection_coordinate_translate {T : ℝ} (hT : T ≠ 0) (j : Axis)
    (x : Bloch.Space) (t : ℝ) :
    cellProjection T (x + (T * t) • Bloch.axisVector j) =
      cellProjection T x + cellOffset j t := by
  funext i
  simp only [cellProjection, cellOffset, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_div, AddCircle.coe_add]
  congr 2
  field_simp

/-- A common directional Lipschitz bound on the real diagonal entries gives the
translation commutator estimate on all `L²` fields. -/
theorem diagonalMaterial_diff_commutator_le {T : ℝ} (hT : T ≠ 0)
    (b : Axis → Bloch.Space →ᵇ ℝ) (hp : ∀ i, Bloch.Periodic T (fun x => (b i x : ℂ)))
    {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ (i j : Axis) (x : Bloch.Space) (t : ℝ),
      |b i (x + (T * t) • Bloch.axisVector j) - b i x| ≤ C * |t|)
    (j : Axis) (t : ℝ) (ht : t ≠ 0) (u : CellL2) :
    ‖cellDifference j t (diagonalMaterial hT b hp u) -
      diagonalMaterial hT b hp (cellDifference j t u)‖ ≤ C * ‖u‖ := by
  let A := diagonalMaterial hT b hp
  let s := cellOffset j t
  let V := cellTranslate s u
  let w := cellTranslate s (A u) - A V
  have hlin : cellDifference j t (A u) - A (cellDifference j t u) = (t : ℂ)⁻¹ • w := by
    simp only [cellDifference, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, map_smul, map_sub, w, V, s, smul_sub]
    abel
  have hw : ‖w‖ ≤ (C * |t|) * ‖u‖ := by
    rw [← cellFourier.norm_map w, ← norm_cellTranslate s u, ← cellFourier.norm_map (cellTranslate s u)]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have hshift : ∀ᵐ q ∂volume, ∀ i, cellFourier (A u) (q + s) i =
        materialOnTorus hT (b i) (hp i) (q + s) * cellFourier u (q + s) i :=
      (preserveTorusAdd s).quasiMeasurePreserving.tendsto_ae.eventually
        (diagonalMaterial_ae hT b hp u)
    filter_upwards [Lp.coeFn_sub (cellFourier (cellTranslate s (A u))) (cellFourier (A V)),
      cellTranslate_ae s (A u), cellTranslate_ae s u, hshift,
      diagonalMaterial_ae hT b hp V] with q hsub htransA htransu hshiftA hA
    have heq : cellFourier w q = cellFourier (cellTranslate s (A u)) q - cellFourier (A V) q := by
      simpa only [w, map_sub, Pi.sub_apply] using hsub
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [heq, EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [PiLp.sub_apply, htransA, hshiftA i, hA i]
    change ‖materialOnTorus hT (b i) (hp i) (q + s) * cellFourier u (q + s) i -
      materialOnTorus hT (b i) (hp i) q * cellFourier (cellTranslate s u) q i‖ ≤ _
    rw [← htransu, ← sub_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
    rw [← projection_coordinate_translate hT j x t, materialOnTorus_projection,
      materialOnTorus_projection, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hLip i j x t
  rw [hlin, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq ?_
  have ht' := (abs_pos.mpr ht).ne'
  rw [show (C * |t|) * ‖u‖ = |t| * (C * ‖u‖) by ring,
    ← mul_assoc, inv_mul_cancel₀ ht', one_mul]

/-- Positive diagonal entries give a coercive material on the whole cell space. -/
theorem diagonalMaterial_coercive {T : ℝ} (hT : T ≠ 0) (b : Axis → Bloch.Space →ᵇ ℝ)
    (hp : ∀ i, Bloch.Periodic T (fun x => (b i x : ℂ))) {m : ℝ}
    (hmin : ∀ i x, m ≤ b i x) (u : CellL2) :
    m * ‖u‖^2 ≤ (inner ℂ u (diagonalMaterial hT b hp u)).re := by
  let v := cellFourier u
  let w := cellFourier (diagonalMaterial hT b hp u)
  rw [← cellFourier.norm_map u, ← cellFourier.inner_map_map, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  change m * (inner ℂ v v).re ≤ (inner ℂ v w).re
  rw [L2.inner_def, L2.inner_def]
  change m * RCLike.re (∫ q, inner ℂ (v q) (v q)) ≤ RCLike.re (∫ q, inner ℂ (v q) (w q))
  have h1 := L2.integrable_inner (𝕜 := ℂ) v v
  have h2 := L2.integrable_inner (𝕜 := ℂ) v w
  rw [← integral_re h1, ← integral_re h2, ← integral_const_mul]
  apply integral_mono_ae (h1.re.const_mul _) h2.re
  filter_upwards [diagonalMaterial_ae hT b hp u] with q hq
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  have hval (i : Axis) : w (cellProjection T x) i =
      (b i x : ℂ) * v (cellProjection T x) i := by
    simpa only [materialOnTorus_projection] using hq i
  change m * (inner ℂ (v _) (v _)).re ≤ (inner ℂ (v _) (w _)).re
  simp only [PiLp.inner_apply, Complex.re_sum, RCLike.inner_apply, hval, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let z := v (cellProjection T x) i
  change m * (z * star z).re ≤ (((b i x : ℂ) * z) * star z).re
  rw [mul_assoc, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_right (hmin i x) (by
    simpa only [RCLike.inner_apply] using (inner_self_nonneg (𝕜 := ℂ) (x := z)))

/-- Electric regularity for the physical positive diagonal material. -/
theorem cellH1_of_diagonalMaterial {T : ℝ} (hT : 0 < T) (k : Wave)
    (b : Axis → Bloch.Space →ᵇ ℝ) (hp : ∀ i, Bloch.Periodic T (fun x => (b i x : ℂ)))
    {m C : ℝ} (hm : 0 < m) (hC : 0 ≤ C) (hmin : ∀ i x, m ≤ b i x)
    (hLip : ∀ (i j : Axis) (x : Bloch.Space) (t : ℝ),
      |b i (x + (T * t) • Bloch.axisVector j) - b i x| ≤ C * |t|)
    {H E d : CellL2}
    (hH : CellCurl (2 * Real.pi / T) k H (diagonalMaterial hT.ne' b hp E))
    (hE : CellCurl (2 * Real.pi / T) k E d) :
    CellH1 E ∧ CellH1 ((curlKernel (2 * Real.pi / T) k).starProjection E) :=
  cellH1_of_cellCurl_commutator (by positivity) k _ hm hC
    (diagonalMaterial_coercive hT.ne' b hp hmin)
    (diagonalMaterial_diff_commutator_le hT.ne' b hp hC hLip) hH hE

theorem directional_lipschitz_of_contDiff_periodic {T : ℝ} (hT : T ≠ 0)
    (b : Axis → Bloch.Space →ᵇ ℝ) (hp : ∀ i, Bloch.Periodic T (fun x => (b i x : ℂ)))
    (hs : ∀ i, ContDiff ℝ 1 (b i : Bloch.Space → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i j : Axis) (x : Bloch.Space) (t : ℝ),
      |b i (x + (T * t) • Bloch.axisVector j) - b i x| ≤ C * |t| := by
  let d (i j : Axis) (x : Bloch.Space) : ℂ :=
    (fderiv ℝ (b i : Bloch.Space → ℝ) x (Bloch.axisVector j) : ℂ)
  have hdper (i j : Axis) : Bloch.Periodic T (d i j) := by
    intro n x
    have heq : (fun y => b i (y + Bloch.latticeVector T n)) = (b i : Bloch.Space → ℝ) := by
      funext y
      exact Complex.ofReal_injective (hp i n y)
    simp only [d, ← fderiv_comp_add_right (Bloch.latticeVector T n), heq]
  have hdc (i j : Axis) : Continuous (d i j) :=
    Complex.continuous_ofReal.comp (((hs i).continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk continuous_const))
  let D (i j : Axis) := descendCell hT (hdper i j) (hdc i j)
  let g (q : Bloch.BrillouinTorus) : ℝ := ∑ i : Axis, ∑ j : Axis, ‖D i j q‖
  have hgc : Continuous g :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (D i j).continuous.norm
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hgc.continuousOn
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Set.mem_univ _))
  have hb (i j : Axis) (x : Bloch.Space) :
      ‖fderiv ℝ (b i : Bloch.Space → ℝ) x (Bloch.axisVector j)‖ ≤ B := by
    let q := cellProjection T x
    have hfirst : ‖D i j q‖ ≤ ∑ l : Axis, ‖D i l q‖ :=
      Finset.single_le_sum (s := Finset.univ) (f := fun l => ‖D i l q‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have hsecond : (∑ l : Axis, ‖D i l q‖) ≤ g q :=
      Finset.single_le_sum (s := Finset.univ) (f := fun p => ∑ l : Axis, ‖D p l q‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)
    have hbound := hfirst.trans (hsecond.trans ((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using hB q (Set.mem_univ _))))
    simpa only [D, q, descendCell_projection, d, Complex.norm_real] using hbound
  refine ⟨|T| * B, mul_nonneg (abs_nonneg _) hB₀, fun i j x t => ?_⟩
  let e := Bloch.axisVector j
  let f (r : ℝ) := b i (x + (T * r) • e)
  have hder (r : ℝ) : HasDerivAt f (T * fderiv ℝ (b i : Bloch.Space → ℝ)
      (x + (T * r) • e) e) r := by
    have hpath : HasDerivAt (fun r : ℝ => x + (T * r) • e) (T • e) r := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id r).const_mul T).smul_const e).const_add x
    have h := (((hs i).differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt r hpath
    simpa only [map_smul, smul_eq_mul] using h
  have hderbound (r : ℝ) : ‖deriv f r‖ ≤ |T| * B := by
    rw [(hder r).deriv, norm_mul, Real.norm_eq_abs T]
    exact mul_le_mul_of_nonneg_left (hb i j _) (abs_nonneg _)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Set.univ)
    (fun r _ => (hder r).differentiableAt) (fun r _ => hderbound r)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  simpa only [f, e, mul_zero, zero_smul, add_zero, sub_zero, Real.norm_eq_abs] using h

/-- A positive (C^1) periodic diagonal dielectric gives one Sobolev
derivative of a weak electric field and of its longitudinal component. -/
theorem cellH1_of_smooth_diagonalMaterial {T : ℝ} (hT : 0 < T) (k : Wave)
    (b : Axis → Bloch.Space →ᵇ ℝ) (hp : ∀ i, Bloch.Periodic T (fun x => (b i x : ℂ)))
    (hs : ∀ i, ContDiff ℝ 1 (b i : Bloch.Space → ℝ)) {m : ℝ}
    (hm : 0 < m) (hmin : ∀ i x, m ≤ b i x)
    {H E d : CellL2} (hH : CellCurl (2 * Real.pi / T) k H (diagonalMaterial hT.ne' b hp E))
    (hE : CellCurl (2 * Real.pi / T) k E d) :
    CellH1 E ∧ CellH1 ((curlKernel (2 * Real.pi / T) k).starProjection E) := by
  obtain ⟨C, hC, hLip⟩ := directional_lipschitz_of_contDiff_periodic hT.ne' b hp hs
  exact cellH1_of_diagonalMaterial hT k b hp hm hC hmin hLip hH hE

end Maxwell.Fiber
