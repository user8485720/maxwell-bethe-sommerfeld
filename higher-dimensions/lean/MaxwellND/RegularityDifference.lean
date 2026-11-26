import MaxwellND.Regularity

/-! # Translation and difference quotients in the hidden Bloch cell -/

noncomputable section
namespace MaxwellND.Cell

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000

local instance regDiffMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance regDiffHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance regDiffProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n : ℕ} {ι : Type*} [Fintype ι]

private def preserveTorusAdd (s : Torus n) :
    MeasurePreserving (fun q => q+s) (volume : Measure (Torus n)) volume :=
  measurePreserving_add_right _ _

private def torusTranslate (s : Torus n) : TorusField n ι →ₗᵢ[ℂ] TorusField n ι :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun q => q+s) (preserveTorusAdd s)

/-- Translation in fractional cell coordinates, realized on genuine Fourier
coefficients by conjugating the Haar-space translation. -/
def cellTranslate (s : Torus n) : Coefficients n ι →L[ℂ] Coefficients n ι :=
  (cellFourier n ι).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((torusTranslate s).toContinuousLinearMap.comp (cellFourier n ι).toLinearIsometry.toContinuousLinearMap)

theorem norm_cellTranslate (s : Torus n) (u : Coefficients n ι) :
    ‖cellTranslate s u‖ = ‖u‖ := by
  change ‖(cellFourier n ι).symm (torusTranslate s (cellFourier n ι u))‖ = _
  rw [(cellFourier n ι).symm.norm_map, (torusTranslate s).norm_map, (cellFourier n ι).norm_map]

theorem cellTranslate_ae (s : Torus n) (u : Coefficients n ι) :
    ∀ᵐ q ∂volume, cellFourier n ι (cellTranslate s u) q = cellFourier n ι u (q+s) := by
  rw [show cellFourier n ι (cellTranslate s u) = torusTranslate s (cellFourier n ι u) from
    (cellFourier n ι).apply_symm_apply _]
  exact Lp.coeFn_compMeasurePreserving _ (preserveTorusAdd s)

private theorem mFourier_add_argument (m : Lattice n) (q s : Torus n) :
    UnitAddTorus.mFourier m (q+s) = UnitAddTorus.mFourier m q * UnitAddTorus.mFourier m s := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply,
    zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

theorem cellTranslate_apply (s : Torus n) (u : Coefficients n ι) (m : Lattice n) :
    cellTranslate s u m = UnitAddTorus.mFourier m s • u m := by
  apply PiLp.ext
  intro i
  change (cellFourier n ι).symm (torusTranslate s (cellFourier n ι u)) m i =
    UnitAddTorus.mFourier m s * u m i
  rw [cellFourier_symm_apply]
  have hu := cellFourier_symm_apply (cellFourier n ι u) m i
  rw [(cellFourier n ι).symm_apply_apply] at hu
  rw [hu]
  let w := UnitAddTorus.mFourier (-m)
  let z := UnitAddTorus.mFourier m s
  let f := cellFourier n ι u
  change (∫ q, w q * torusTranslate s f q i) = z * (∫ q, w q * f q i)
  rw [← integral_const_mul, ← integral_add_right_eq_self (fun q => z * (w q * f q i)) s]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving f (preserveTorusAdd s)] with q hq
  change torusTranslate s f q = f (q+s) at hq
  rw [hq, show w (q+s) = w q * w s from mFourier_add_argument (-m) q s]
  have hzw : z * w s = 1 := by
    dsimp only [z,w]
    rw [← UnitAddTorus.mFourier_add, add_neg_cancel, UnitAddTorus.mFourier_zero]
    rfl
  calc
    _ = (z * w s) * (w q * f (q+s) i) := by rw [hzw, one_mul]
    _ = _ := by ring

/-- Translation by a fractional displacement in one coordinate. -/
def cellOffset (j : Fin n) (t : ℝ) : Torus n :=
  fun i => ((t * (Pi.single j (1 : ℝ) : Fin n → ℝ) i : ℝ) : UnitAddCircle)

private theorem mFourier_cellOffset (j : Fin n) (t : ℝ) (m : Lattice n) :
    UnitAddTorus.mFourier m (cellOffset j t) =
      Complex.exp ((t : ℂ) * (2*Real.pi*(m j : ℝ) : ℝ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single j]
  · simp only [cellOffset, Pi.single_eq_same, mul_one, fourier_coe_apply,
      Complex.ofReal_one, div_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
    congr 1
    ring
  · intro i _ hi
    simp [cellOffset, Pi.single_eq_of_ne hi]
  · simp

/-- A difference quotient is bounded separately for each fixed nonzero step. -/
def cellDifference (j : Fin n) (t : ℝ) : Coefficients n ι →L[ℂ] Coefficients n ι :=
  ((t : ℂ)⁻¹) • (cellTranslate (cellOffset j t) - ContinuousLinearMap.id ℂ (Coefficients n ι))

def cellDifferenceSymbol (j : Fin n) (t : ℝ) (m : Lattice n) : ℂ :=
  (t : ℂ)⁻¹ * (Complex.exp ((t : ℂ) * (2*Real.pi*(m j : ℝ) : ℝ) * Complex.I) - 1)

theorem cellDifference_apply (j : Fin n) (t : ℝ) (u : Coefficients n ι) (m : Lattice n) :
    cellDifference j t u m = cellDifferenceSymbol j t m • u m := by
  change (t : ℂ)⁻¹ • (cellTranslate (cellOffset j t) u m - u m) = _
  rw [cellTranslate_apply, mFourier_cellOffset]
  let z := Complex.exp ((t : ℂ) * (2*Real.pi*(m j : ℝ) : ℝ) * Complex.I)
  change (t : ℂ)⁻¹ • (z • u m - u m) = ((t : ℂ)⁻¹ * (z-1)) • u m
  rw [← smul_smul, sub_smul, one_smul]

theorem norm_cellDifferenceSymbol_le (j : Fin n) {t : ℝ} (ht : t ≠ 0) (m : Lattice n) :
    ‖cellDifferenceSymbol j t m‖ ≤ 4*Real.pi*|(m j : ℝ)| := by
  let z := (t : ℂ) * (2*Real.pi*(m j : ℝ) : ℝ) * Complex.I
  have hzre : z.re = 0 := by simp [z, Complex.mul_re, Complex.mul_im]
  have hsmall : ‖Complex.exp z - 1‖ ≤ 2*‖z‖ := by
    by_cases hz : ‖z‖ ≤ 1
    · exact Complex.norm_exp_sub_one_le hz
    · have hnorm : ‖Complex.exp z‖ = 1 := by rw [Complex.norm_exp, hzre, Real.exp_zero]
      linarith [norm_sub_le (Complex.exp z) 1, norm_one (α := ℂ)]
  change ‖(t : ℂ)⁻¹ * (Complex.exp z - 1)‖ ≤ _
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr (abs_nonneg t))).trans
  have ht' : 0 < |t| := abs_pos.mpr ht
  have hz : ‖z‖ = |t| * (2*Real.pi*|(m j : ℝ)|) := by
    simp [z, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le, mul_assoc]
  rw [hz, show 2 * (|t| * (2*Real.pi*|(m j : ℝ)|)) =
    |t| * (4*Real.pi*|(m j : ℝ)|) by ring, ← mul_assoc, inv_mul_cancel₀ ht'.ne', one_mul]

def cellDerivativeSymbol (j : Fin n) (m : Lattice n) : ℂ :=
  (2*Real.pi*(m j : ℝ) : ℝ) * Complex.I

theorem tendsto_cellDifferenceSymbol (j : Fin n) (m : Lattice n) :
    Tendsto (fun t => cellDifferenceSymbol j t m) (𝓝[≠] (0 : ℝ))
      (𝓝 (cellDerivativeSymbol j m)) := by
  let w := cellDerivativeSymbol j m
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have h := (hid.mul_const w).cexp
  have h' : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * w)) w 0 := by simpa using h
  simpa [cellDifferenceSymbol, w, cellDerivativeSymbol, mul_assoc, Complex.real_smul,
    Complex.ofReal_inv] using h'.tendsto_slope_zero

theorem cellH1_of_diff_bound (u : Coefficients n ι)
    (h : ∀ j : Fin n, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, t ≠ 0 → ‖cellDifference j t u‖ ≤ B) :
    CellH1 u := by
  intro j
  obtain ⟨B, _, hB⟩ := h j
  have hpi : 0 < (2*Real.pi)^2 := by positivity
  apply summable_of_sum_le (c := B^2 / (2*Real.pi)^2) (fun _ => by positivity)
  intro s
  apply (le_div_iff₀ hpi).mpr
  have ht (m : Lattice n) :
      Tendsto (fun t => ‖cellDifference j t u m‖^2) (𝓝[≠] (0 : ℝ))
        (𝓝 ((2*Real.pi)^2 * ((m j : ℝ)^2 * ‖u m‖^2))) := by
    have hlim := ((tendsto_cellDifferenceSymbol j m).smul
      (tendsto_const_nhds (x := u m))).norm.pow 2
    simp only [cellDerivativeSymbol, norm_smul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at hlim
    simpa only [cellDifference_apply, norm_smul, mul_pow, mul_assoc] using hlim
  have hsum := tendsto_finset_sum (s := s) (fun m _ => ht m)
  have hb : ∑ m ∈ s, (2*Real.pi)^2 * ((m j : ℝ)^2 * ‖u m‖^2) ≤ B^2 := by
    apply le_of_tendsto hsum
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with t ht'
    have ht₂ : t ≠ 0 := ht'
    have hs := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (cellDifference j t u) s
    norm_num at hs
    exact hs.trans (pow_le_pow_left₀ (norm_nonneg _) (hB t ht₂) 2)
  rwa [← Finset.mul_sum, mul_comm] at hb

/-- Fourier realization of the first fractional derivative. -/
def cellDerivative {u : Coefficients n ι} (hu : CellH1 u) (j : Fin n) : Coefficients n ι :=
  ⟨fun m => cellDerivativeSymbol j m • u m,
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2 <| by
      have hs := (hu j).mul_left ((2*Real.pi)^2)
      simpa only [cellDerivativeSymbol, ENNReal.toReal_ofNat, Real.rpow_two,
        norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, mul_assoc] using hs⟩

theorem cellDerivative_apply {u : Coefficients n ι} (hu : CellH1 u) (j : Fin n) (m : Lattice n) :
    cellDerivative hu j m = cellDerivativeSymbol j m • u m := rfl

private theorem diff_le_sq {u : Coefficients n ι} (hu : CellH1 u) (j : Fin n)
    {t : ℝ} (ht : t ≠ 0) :
    ‖cellDifference j t u‖^2 ≤ (4*Real.pi)^2 * (∑' m : Lattice n, (m j : ℝ)^2 * ‖u m‖^2) := by
  have hs : HasSum (fun m : Lattice n => ‖cellDifference j t u m‖^2) (‖cellDifference j t u‖^2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) (cellDifference j t u)
  apply hasSum_le _ hs (((hu j).hasSum).mul_left _)
  intro m
  rw [cellDifference_apply, norm_smul, mul_pow]
  calc
    _ ≤ (4*Real.pi*|(m j : ℝ)|)^2 * ‖u m‖^2 := by
      apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (norm_cellDifferenceSymbol_le j ht m) 2) (sq_nonneg _)
    _ = _ := by rw [mul_pow, sq_abs, mul_assoc]

theorem cellH1_diff_bound {u : Coefficients n ι} (hu : CellH1 u) (j : Fin n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, t ≠ 0 → ‖cellDifference j t u‖ ≤ B := by
  let a : ℝ := (4*Real.pi)^2 * (∑' m : Lattice n, (m j : ℝ)^2 * ‖u m‖^2)
  have ha : 0 ≤ a := mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => by positivity)
  refine ⟨Real.sqrt a, Real.sqrt_nonneg _, fun t ht => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt ha]
  exact diff_le_sq hu j ht

theorem Exterior.cellDifference {k : Symbol.Wavevector n} {u : Electric n} {b : Magnetic n}
    (h : Exterior k u b) (j : Fin n) (t : ℝ) :
    Exterior k (cellDifference j t u) (cellDifference j t b) := by
  intro m
  rw [cellDifference_apply, cellDifference_apply, map_smul, h m]

theorem Codifferential.cellDifference {k : Symbol.Wavevector n} {b : Magnetic n} {u : Electric n}
    (h : Codifferential k b u) (j : Fin n) (t : ℝ) :
    Codifferential k (cellDifference j t b) (cellDifference j t u) := by
  intro m
  rw [cellDifference_apply, cellDifference_apply, map_smul, h m]

private theorem alternating_difference {B : Magnetic n} (hB : ∀ m, Alternating (B m))
    (j : Fin n) (t : ℝ) (m : Lattice n) :
    Alternating (cellDifference j t B m) := by
  rw [cellDifference_apply]
  intro r s
  change cellDifferenceSymbol j t m * B m (s,r) = -(cellDifferenceSymbol j t m * B m (r,s))
  rw [hB m r s, mul_neg]

private theorem coercive_projected_bound {m M : ℝ} (hm : 0 < m)
    (A : Electric n →L[ℂ] Electric n) (hA : ∀ u, m*‖u‖^2 ≤ (inner ℂ u (A u)).re)
    (x y r w : Electric n) (hzero : inner ℂ x w = 0) (he : A x = w - (A y+r))
    (hM : ‖A‖*‖y‖ + ‖r‖ ≤ M) : ‖x‖ ≤ M/m := by
  have hM₀ : 0 ≤ M := (by positivity : 0 ≤ ‖A‖*‖y‖+‖r‖).trans hM
  have hc : m*‖x‖^2 ≤ ‖x‖*M := calc
    _ ≤ (inner ℂ x (A x)).re := hA x
    _ = -(inner ℂ x (A y+r)).re := by rw [he, inner_sub_right, hzero, zero_sub, Complex.neg_re]
    _ ≤ ‖inner ℂ x (A y+r)‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    _ ≤ ‖x‖*‖A y+r‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖*M := mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans ((add_le_add_left (A.le_opNorm y) _).trans hM)) (norm_nonneg _)
  by_cases hx : ‖x‖ = 0
  · rw [hx]
    exact div_nonneg hM₀ hm.le
  · apply (le_div_iff₀ hm).mpr
    refine le_of_mul_le_mul_left ?_ ((norm_nonneg x).lt_of_ne' hx)
    nlinarith only [hc]

/-- First derivatives of an actual weak electric field. The only material
inputs are uniform coercivity and its bounded difference-quotient commutators.
A genuine codifferential equation ensures orthogonality to the electric
kernel, even at a zero shifted wavevector. -/
theorem electric_H1_of_constitutive_source {k : Symbol.Wavevector n}
    (A : Electric n →L[ℂ] Electric n) {m K : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hA : ∀ u, m*‖u‖^2 ≤ (inner ℂ u (A u)).re)
    (hcomm : ∀ (j : Fin n) (t : ℝ), t ≠ 0 → ∀ u : Electric n,
      ‖cellDifference j t (A u) - A (cellDifference j t u)‖ ≤ K*‖u‖)
    {B C : Magnetic n} {E F : Electric n}
    (hB : ∀ q, Alternating (B q)) (hD : Codifferential k B (A E+F))
    (hE : Exterior k E C) (hF : CellH1 F) : CellH1 E := by
  let P := electricKernelPart k E
  let S := electricTransversePart k E
  have hsplit : E = P+S := by dsimp only [P,S,electricTransversePart]; abel
  have hP : Exterior k P 0 := electricKernelPart_exterior k E
  have hS : CellH1 S := electricTransversePart_H1 hE
  apply cellH1_of_diff_bound
  intro j
  obtain ⟨Y,hY,hY'⟩ := cellH1_diff_bound hS j
  obtain ⟨Z,hZ,hZ'⟩ := cellH1_diff_bound hF j
  let L := (‖A‖*Y + (K*‖E‖+Z))/m
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨L+Y, add_nonneg hL hY, fun t ht => ?_⟩
  let Q : Electric n →L[ℂ] Electric n := cellDifference j t
  let x := Q P
  let y := Q S
  let r := (Q (A E) - A (Q E)) + Q F
  have hx : Exterior k x 0 := by
    simpa only [x,Q,map_zero] using hP.cellDifference j t
  have hg := green (alternating_difference hB j t) hx (hD.cellDifference j t)
  have hg' : (2 : ℂ) * inner ℂ (Q (A E+F)) x = 0 := by
    simpa only [inner_zero_right] using hg.symm
  have hz : inner ℂ x (Q (A E+F)) = 0 :=
    inner_eq_zero_symm.mp ((mul_eq_zero.mp hg').resolve_left (by norm_num : (2 : ℂ) ≠ 0))
  have hQ : Q E = x+y := by
    change Q E = Q P + Q S
    rw [← map_add Q]
    exact congrArg Q hsplit
  have heq : A x = Q (A E+F) - (A y+r) := by
    dsimp only [r]
    rw [map_add Q, hQ, map_add A]
    abel
  have hxB : ‖x‖ ≤ L := by
    apply coercive_projected_bound hm A hA x y r (Q (A E+F)) hz heq
    exact add_le_add (mul_le_mul_of_nonneg_left (hY' t ht) (norm_nonneg _))
      ((norm_add_le _ _).trans (add_le_add (hcomm j t ht E) (hZ' t ht)))
  rw [show cellDifference j t E = Q E by rfl, hQ]
  exact (norm_add_le _ _).trans (add_le_add hxB (hY' t ht))

theorem cellH1_zero_electric : CellH1 (0 : Electric n) := by
  apply cellH1_of_diff_bound
  exact fun _ => ⟨0, le_rfl, fun _ _ => by simp⟩

/-- The closed magnetic field and the full electric field of a genuine weak
pair gain one derivative under the stated constitutive bounds. -/
theorem cellH1_of_pair_with_commutators {k : Symbol.Wavevector n}
    (A : Electric n →L[ℂ] Electric n) {m K z : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (hz : z ≠ 0)
    (hA : ∀ u, m*‖u‖^2 ≤ (inner ℂ u (A u)).re)
    (hcomm : ∀ (j : Fin n) (t : ℝ), t ≠ 0 → ∀ u : Electric n,
      ‖cellDifference j t (A u) - A (cellDifference j t u)‖ ≤ K*‖u‖)
    {B : Magnetic n} {E : Electric n} (h : Pair k A z B E) : CellH1 B ∧ CellH1 E := by
  refine ⟨magnetic_H1_of_pair hz h, ?_⟩
  have hD : Codifferential k B (A E + 0) := by simpa only [add_zero] using h.1
  exact electric_H1_of_constitutive_source A hm hK hA hcomm
    (fun q => ((pair_closed hz h) q).choose) hD h.2 cellH1_zero_electric

end MaxwellND.Cell
