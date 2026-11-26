import Maxwell.Grating

/-! # Grating block growth and the Floquet band estimate

The transfer growth and current bound are proved for Euclidean operator norms. The
final integration step applies to a Lipschitz band whose phase derivative satisfies
the stated bound almost everywhere. -/

noncomputable section
open Matrix MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Topology NNReal

namespace Maxwell.Grating

open Polynomial in
/-- With two distinct root-of-unity Floquet multipliers, the full repeated cell
transfer is exactly the identity. -/
theorem root_of_unity_monodromy {𝕜 : Type*} [Field 𝕜]
    (M : Matrix (Fin 2) (Fin 2) 𝕜) (N : ℕ) {u v : 𝕜} (huv : u ≠ v)
    (hu : M.charpoly.IsRoot u) (hv : M.charpoly.IsRoot v)
    (huN : u ^ N = 1) (hvN : v ^ N = 1) : M ^ N = 1 := by
  simp [IsRoot, Matrix.charpoly_fin_two] at hu hv
  have hprod : (u-v) * (u+v-M.trace) = 0 := by linear_combination hu - hv
  have htr : M.trace = u+v :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr huv))).symm
  rw [htr] at hu
  have hd : M.det = u*v := by linear_combination hu
  have hchar : M.charpoly = (X - C u) * (X - C v) := by
    rw [Matrix.charpoly_fin_two, htr, hd, map_add, map_mul]
    ring
  have hcop := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr huv).isUnit
  have hn : M.charpoly ∣ X ^ N - 1 := by
    rw [hchar]
    apply hcop.mul_dvd <;> rw [dvd_iff_isRoot] <;> simp [IsRoot, huN, hvN]
  obtain ⟨d, he⟩ := hn
  have h := congrArg (aeval M) he
  simpa [M.aeval_self_charpoly, sub_eq_zero] using h

private theorem characteristic_det (M : Mat) (r : ℝ) :
    (M - r • (1 : Mat)).det = r ^ 2 - M.trace * r + M.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

private theorem pow_norm_of_real_root (M : Mat) (r : ℝ)
    (hr : (M - r • (1 : Mat)).det = 0) (n : ℕ) :
    |r| ^ n ≤ ‖M ^ n‖ := by
  obtain ⟨v, hv, hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hr
  have heig : M *ᵥ v = r • v := by
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] using hk
  have hpow (k : ℕ) : (M ^ k) *ᵥ v = r ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul,
        pow_succ]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 v
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr fun h => hv (congrArg WithLp.ofLp h)
  have hn := (M ^ n).l2_opNorm_mulVec x
  change ‖WithLp.toLp 2 ((M ^ n) *ᵥ v)‖ ≤ ‖M ^ n‖ * ‖x‖ at hn
  rw [hpow, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_pow] at hn
  exact le_of_mul_le_mul_right hn hx

/-- The sign of the trace is unrestricted. A real root of the characteristic
polynomial has modulus exp(arcosh(|tr|/2)), including the parabolic endpoint. -/
theorem repeated_transfer_growth (M : Mat) (g : ℝ) (hg : 0 ≤ g) (hdet : M.det = 1)
    (htr : 2 + g / 2 ≤ |M.trace|) (n : ℕ) :
    Real.exp (n * Real.arcosh (1 + g / 4)) ≤ ‖M ^ n‖ := by
  let t := |M.trace| / 2
  have ht : 1 ≤ t := by dsimp [t]; linarith
  let r := Real.exp (Real.arcosh t)
  have hrpos : 0 < r := Real.exp_pos _
  have hpoly : r ^ 2 - 2 * t * r + 1 = 0 := by
    dsimp [r]
    rw [Real.exp_arcosh ht]
    nlinarith only [Real.sq_sqrt (show 0 ≤ t ^ 2 - 1 by nlinarith [sq_nonneg (t-1)])]
  have hgrowth : r ^ n ≤ ‖M ^ n‖ := by
    by_cases h : 0 ≤ M.trace
    · have ht' : 2 * t = M.trace := by rw [show 2 * t = |M.trace| by dsimp [t]; ring, abs_of_nonneg h]
      have hd : (M - r • (1 : Mat)).det = 0 := by
        rw [characteristic_det, hdet, ← ht']
        exact hpoly
      simpa [abs_of_pos hrpos] using pow_norm_of_real_root M r hd n
    · have ht' : 2 * t = -M.trace := by rw [show 2 * t = |M.trace| by dsimp [t]; ring, abs_of_neg (lt_of_not_ge h)]
      have hd : (M - (-r) • (1 : Mat)).det = 0 := by
        rw [characteristic_det, hdet]
        nlinarith only [hpoly, congrArg (· * r) ht']
      simpa [abs_of_pos hrpos] using pow_norm_of_real_root M (-r) hd n
  apply le_trans _ hgrowth
  rw [Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  apply (Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr
  dsimp [t]
  linarith

private def quarterTurn : Mat := !![0, -1; 1, 0]

private theorem quarterTurn_unitary : quarterTurn ∈ unitary Mat := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [quarterTurn, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]

private theorem adjugate_norm (Y : Mat) : ‖Y.adjugate‖ = ‖Y‖ := by
  have h : Y.adjugate = -(quarterTurn * Yᴴ * quarterTurn) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, quarterTurn, Matrix.vecMul, vecHead, vecTail, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h, norm_neg, CStarRing.norm_mul_mem_unitary _ quarterTurn_unitary,
    CStarRing.norm_mem_unitary_mul _ quarterTurn_unitary, Matrix.l2_opNorm_conjTranspose]

/-- Endpoint state matrices control the current even when either state is singular. -/
theorem transfer_current_bound (M Y₀ Y₁ : Mat) (htransfer : M * Y₀ = Y₁) :
    |Y₀.det| * ‖M‖ ≤ ‖Y₁‖ * ‖Y₀‖ := by
  have h : Y₁ * Y₀.adjugate = Y₀.det • M := by
    rw [← htransfer, mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, mul_one]
  have hn := Matrix.l2_opNorm_mul Y₁ Y₀.adjugate
  simpa [h, norm_smul, Real.norm_eq_abs, adjugate_norm] using hn

theorem repeated_block_current (M : Mat) (g H : ℝ) (n : ℕ) (hg : 0 ≤ g) (hdet : M.det = 1)
    (htr : 2 + g / 2 ≤ |M.trace|) {q : ℝ → ℝ} (s : SolutionPair q) (left right x : ℝ)
    (htransfer : M ^ n * s.state left = s.state right)
    (hstates : ‖s.state right‖ * ‖s.state left‖ ≤ H) :
    |s.current x| ≤ H * Real.exp (-(n * Real.arcosh (1 + g / 4))) := by
  rw [s.current_conserved x left, s.current_eq_det left, Real.exp_neg, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  exact (mul_le_mul_of_nonneg_left (repeated_transfer_growth _ _ hg hdet htr n)
    (abs_nonneg _)).trans ((transfer_current_bound _ _ _ htransfer).trans hstates)

/-- Differentiate the integral of the translate of a Lipschitz function in two ways.
This proves the fundamental theorem with an almost-everywhere derivative hypothesis
for the phase estimate, including bands with corners. -/
private theorem integral_deriv_of_lipschitz (f : ℝ → ℝ) {K : ℝ≥0}
    (hf : LipschitzWith K f) (a b : ℝ) : (∫ t in a..b, deriv f t) = f b - f a := by
  have hcont := hf.continuous
  have ht : HasDerivAt (fun x => ∫ t in a..b, f (t + x)) (∫ t in a..b, deriv f t) 0 := by
    apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
      (F := fun x t : ℝ => f (t + x)) (F' := deriv f) (a := a) (b := b)
      (μ := volume) (s := univ) (bound := fun _ => (K : ℝ)) univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall (fun x =>
        (hcont.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    · simpa using hcont.intervalIntegrable (μ := volume) a b
    · exact aestronglyMeasurable_deriv _ _
    · apply Eventually.of_forall
      intro t _
      apply LipschitzOnWith.of_dist_le_mul
      intro x _ y _
      simpa [Real.dist_eq] using hf.dist_le_mul (t+x) (t+y)
    · exact intervalIntegrable_const
    · filter_upwards [hf.ae_differentiableAt (μ := volume)] with t h _
      simpa using ((show HasDerivAt f (deriv f t) (t+0) by simpa using h.hasDerivAt).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_add t))
  let prim (x : ℝ) := ∫ u in (0 : ℝ)..x, f u
  have hprim (x : ℝ) : HasDerivAt prim (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hs (c : ℝ) : HasDerivAt (fun x => prim (c+x)) (f c) 0 := by
    simpa [Function.comp_def] using (hprim (c+0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add c)
  have heq (x : ℝ) : prim (b+x) - prim (a+x) = ∫ t in a..b, f (t+x) := by
    rw [intervalIntegral.integral_comp_add_right]
    exact intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)
  exact ht.unique (((hs b).sub (hs a)).congr_of_eventuallyEq
    (Eventually.of_forall fun x => (heq x).symm))

/-- Integrating the a.e. speed bound for an ordered, clipped band across one phase
interval gives the manuscript's exponential width. -/
theorem band_width (f : ℝ → ℝ) (H η : ℝ) (n : ℕ) (hH : 0 ≤ H)
    (a b : ℝ) (ha : a ∈ Icc (-Real.pi) Real.pi) (hb : b ∈ Icc (-Real.pi) Real.pi)
    {K : ℝ≥0} (hf : LipschitzOnWith K f (Icc (-Real.pi) Real.pi))
    (hd : ∀ᵐ θ : ℝ, θ ∈ Icc (-Real.pi) Real.pi →
      |deriv f θ| ≤ 2 * H * Real.exp (-(n * η))) :
    |f b - f a| ≤ 4 * Real.pi * H * Real.exp (-(n * η)) := by
  have hsub := Set.uIcc_subset_Icc ha hb
  obtain ⟨F, hF, hEq⟩ := hf.extend_real
  have hfund := integral_deriv_of_lipschitz F hF a b
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a := a) (b := b) (f := deriv F) (C := 2 * H * Real.exp (-(n * η))) (by
      filter_upwards [hd, volume.ae_ne (-Real.pi), volume.ae_ne Real.pi] with x hx hleft hright hmem
      have hI := hsub (Set.uIoc_subset_uIcc hmem)
      have hnear : f =ᶠ[𝓝 x] F := Filter.mem_of_superset
        (Icc_mem_nhds (lt_of_le_of_ne hI.1 hleft.symm) (lt_of_le_of_ne hI.2 hright)) hEq
      rw [← hnear.deriv_eq, Real.norm_eq_abs]
      exact hx hI)
  rw [hfund, Real.norm_eq_abs, ← hEq ha, ← hEq hb] at hi
  have hab : |b - a| ≤ 2 * Real.pi := abs_le.mpr ⟨by linarith [hb.1, ha.2], by linarith [hb.2, ha.1]⟩
  nlinarith only [hi, mul_le_mul_of_nonneg_left hab
    (show 0 ≤ 2 * H * Real.exp (-(n * η)) by positivity)]

end Maxwell.Grating
