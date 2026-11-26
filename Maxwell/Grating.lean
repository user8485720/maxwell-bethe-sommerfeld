import Mathlib

/-! # Transfer matrices for the signed grating

The real second order equation is written as two scalar first order equations.
All matrix norms in this file are Euclidean operator norms. -/

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Maxwell.Grating

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def generator (q : ℝ) : Mat := !![0, 1; q, 0]
def kick : Mat := !![0, 0; 1, 0]
def commutator : Mat := !![-1, 0; 0, 1]

theorem kick_commutator (q : ℝ) :
    kick * generator q - generator q * kick = commutator := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [kick, generator, commutator, Matrix.mul_apply, Fin.sum_univ_two]

/-- Fundamental solutions with real initial conditions. The two columns can also be the
real and imaginary parts of a complex Bloch solution. -/
structure SolutionPair (q : ℝ → ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  du : ℝ → ℝ
  dv : ℝ → ℝ
  hu : ∀ x, HasDerivAt u (du x) x
  hv : ∀ x, HasDerivAt v (dv x) x
  hdu : ∀ x, HasDerivAt du (q x * u x) x
  hdv : ∀ x, HasDerivAt dv (q x * v x) x

namespace SolutionPair

variable {q : ℝ → ℝ} (s : SolutionPair q)

def state (x : ℝ) : Mat := !![s.u x, s.v x; s.du x, s.dv x]

def current (x : ℝ) : ℝ := s.u x * s.dv x - s.v x * s.du x

theorem current_eq_det (x : ℝ) : s.current x = (s.state x).det := by
  rw [current, state, Matrix.det_fin_two_of]

theorem current_eq_im (x : ℝ) :
    s.current x =
      (star (⟨s.u x, s.v x⟩ : ℂ) * (⟨s.du x, s.dv x⟩ : ℂ)).im := by
  simp [current, Complex.mul_im]
  ring

theorem hasDerivAt_current (x : ℝ) : HasDerivAt s.current 0 x := by
  have h := ((s.hu x).mul (s.hdv x)).sub ((s.hv x).mul (s.hdu x))
  convert h using 1
  ring

theorem current_conserved (x y : ℝ) : s.current x = s.current y :=
  is_const_of_deriv_eq_zero (fun t => (s.hasDerivAt_current t).differentiableAt)
    (fun t => (s.hasDerivAt_current t).deriv) x y

theorem det_state_one (h : s.state 0 = 1) (x : ℝ) : (s.state x).det = 1 := by
  rw [← s.current_eq_det, s.current_conserved x 0, s.current_eq_det, h, Matrix.det_one]

/-- The interaction variable and its derivative, expressed in terms of the first row
of the fundamental solution. These identities only require determinant one. -/
theorem conjugated_kick (h : s.state 0 = 1) (x : ℝ) :
    (s.state x)⁻¹ * kick * s.state x =
      !![-s.v x * s.u x, -s.v x * s.v x; s.u x * s.u x, s.u x * s.v x] := by
  rw [Matrix.inv_def, s.det_state_one h, Ring.inverse_one, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [state, kick, Matrix.adjugate_fin_two_of, Matrix.mul_apply, Fin.sum_univ_two]

theorem conjugated_commutator (h : s.state 0 = 1) (x : ℝ) :
    (s.state x)⁻¹ * commutator * s.state x =
      !![-s.dv x * s.u x - s.v x * s.du x, -s.dv x * s.v x - s.v x * s.dv x;
          s.du x * s.u x + s.u x * s.du x, s.du x * s.v x + s.u x * s.dv x] := by
  rw [Matrix.inv_def, s.det_state_one h, Ring.inverse_one, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [state, commutator, Matrix.adjugate_fin_two_of, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem hasDerivAt_interaction_entry (h : s.state 0 = 1) (x : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t => ((s.state t)⁻¹ * kick * s.state t) i j)
      (((s.state x)⁻¹ * commutator * s.state x) i j) x := by
  simp_rw [s.conjugated_kick h, s.conjugated_commutator h]
  fin_cases i <;> fin_cases j
  · convert ((s.hv x).neg.mul (s.hu x)) using 1
    dsimp
    ring
  · convert ((s.hv x).neg.mul (s.hv x)) using 1
    dsimp
    ring
  · exact (s.hu x).mul (s.hu x)
  · exact (s.hu x).mul (s.hv x)

end SolutionPair

/-- The trace defect identity uses unimodularity at the exact perturbed transfer. -/
theorem trace_eq_two_sub_det (M : Mat) (h : M.det = 1) : M.trace = 2 - (M - 1).det := by
  rw [Matrix.det_fin_two] at h
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  linarith only [h]

theorem abs_entry_le_opNorm (Z : Mat) (i j : Fin 2) : |Z i j| ≤ ‖Z‖ := by
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single j 1)
  have h := PiLp.norm_apply_le
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm (Z *ᵥ e)) i
  have h' := h.trans (Z.l2_opNorm_mulVec e)
  simpa [e, Matrix.mulVec_single_one, Real.norm_eq_abs, PiLp.norm_toLp_single] using h'

/-- The entry estimates already suffice for the factor one half retained in the manuscript. -/
theorem signed_defect_det (Z : Mat) (hZ : ‖Z‖ ≤ 1 / 4) :
    (-commutator + Z).det ≤ -(1 / 2 : ℝ) := by
  have bound (i j : Fin 2) := (abs_entry_le_opNorm Z i j).trans hZ
  have h₁ : (3 / 4 : ℝ) ≤ 1 + Z 0 0 := by linarith [(abs_le.mp (bound 0 0)).1]
  have h₂ : (3 / 4 : ℝ) ≤ 1 - Z 1 1 := by linarith [(abs_le.mp (bound 1 1)).2]
  have hdiag := mul_le_mul h₁ h₂ (by norm_num) (by linarith)
  have hoff := mul_le_mul (bound 0 1) (bound 1 0) (abs_nonneg _) (by norm_num)
  rw [← abs_mul, abs_le] at hoff
  simp [Matrix.det_fin_two, commutator]
  nlinarith only [hdiag, hoff.1]

/-- The perturbation size is signed. The argument yields the same gap for either sign. -/
theorem signed_trace_gain (Z M : Mat) (p h : ℝ) (hZ : ‖Z‖ ≤ 1 / 4)
    (hM : M = 1 + (p * h ^ 2) • (-commutator + Z)) (hdet : M.det = 1) :
    2 + p ^ 2 * h ^ 4 / 2 ≤ M.trace := by
  rw [trace_eq_two_sub_det M hdet, hM, add_sub_cancel_left, Matrix.det_smul]
  simp only [Fintype.card_fin]
  have := mul_le_mul_of_nonneg_left (signed_defect_det Z hZ) (sq_nonneg (p * h ^ 2))
  nlinarith only [this]

end Maxwell.Grating
