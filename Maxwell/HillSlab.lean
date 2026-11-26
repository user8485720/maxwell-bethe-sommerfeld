import Maxwell.HillLibrary
import Maxwell.HillBand
import Maxwell.GratingODE

/-! # Transfer through a matching finite slab in the assembled potential -/
noncomputable section
namespace Maxwell.Hill
open Set Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

private theorem slab_wronskian {q Q f df u du : ℝ → ℝ} {a L : ℝ} (hL : 0 ≤ L)
    (heq : ∀ x ∈ Icc 0 L, Q (a+x) = q x)
    (hf : ∀ x, HasDerivAt f (df x) x) (hdf : ∀ x, HasDerivAt df (q x*f x) x)
    (hu : ∀ x, HasDerivAt u (du x) x) (hdu : ∀ x, HasDerivAt du (Q x*u x) x) :
    f L * du (a+L) - df L * u (a+L) = f 0 * du a - df 0 * u a := by
  let w := fun t => f t * du (t+a) - df t * u (t+a)
  have hd (t : ℝ) (ht : t ∈ uIcc 0 L) : HasDerivAt w 0 t := by
    rw [uIcc_of_le hL] at ht
    have hh := ((hf t).mul ((hdu (t+a)).comp_add_const t a)).sub
      ((hdf t).mul ((hu (t+a)).comp_add_const t a))
    rw [show Q (t+a) = q t from (congrArg Q (add_comm t a)).trans (heq t ht)] at hh
    convert hh using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_const)
  have h' : w L = w 0 := sub_eq_zero.mp (by simpa using h.symm)
  simpa only [w, zero_add, add_comm L a] using h'

private theorem slab_scalar_transfer {q Q : ℝ → ℝ} {a L : ℝ} (hL : 0 ≤ L)
    (heq : ∀ x ∈ Icc 0 L, Q (a+x) = q x) (s : BasisPair q) (hs : s.state 0 = 1)
    {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x) (hdu : ∀ x, HasDerivAt du (Q x*u x) x) :
    u (a+L) = s.u L*u a + s.v L*du a ∧ du (a+L) = s.du L*u a + s.dv L*du a := by
  have h (i j : Fin 2) := congrArg (fun M : Mat => M i j) hs
  have h0 : s.u 0 = 1 ∧ s.v 0 = 0 ∧ s.du 0 = 0 ∧ s.dv 0 = 1 := by
    simpa [Grating.SolutionPair.state] using
      (show _ ∧ _ ∧ _ ∧ _ from ⟨h 0 0,h 0 1,h 1 0,h 1 1⟩)
  have h₁ := slab_wronskian hL heq s.hu s.hdu hu hdu
  have h₂ := slab_wronskian hL heq s.hv s.hdv hu hdu
  rcases h0 with ⟨h0,h1,h2,h3⟩
  simp only [h0,h1,h2,h3,one_mul,zero_mul,sub_zero,zero_sub] at h₁ h₂
  have hdet := s.det_state_one hs L
  rw [Grating.SolutionPair.state, Matrix.det_fin_two_of] at hdet
  constructor
  · linear_combination s.v L*h₁ - s.u L*h₂ - u (a+L)*hdet
  · linear_combination s.dv L*h₁ - s.du L*h₂ - du (a+L)*hdet

/-- If a slab agrees with n copies of a library profile measured from its
left endpoint, its actual transfer is the nth power of the library monodromy. -/
theorem matching_slab_transfer {q Q : ℝ → ℝ} {T a : ℝ} (hT : 0 < T) (n : ℕ)
    (heq : ∀ x ∈ Icc 0 ((n:ℝ)*T), Q (a+x) = q x)
    (hp : Function.Periodic q T) (s : BasisPair q) (hs : s.state 0 = 1) (y : BasisPair Q) :
    (s.state T)^n * y.state a = y.state (a+(n:ℝ)*T) := by
  let L := (n:ℝ)*T
  have hpow : s.state L = (s.state T)^n := by
    simpa only [zero_add,hs,one_mul,L] using fundamental_nat_period s hs T hp 0 n
  rw [← hpow]
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) hT.le
  have hu := slab_scalar_transfer hL heq s hs y.hu y.hdu
  have hv := slab_scalar_transfer hL heq s hs y.hv y.hdv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Grating.SolutionPair.state] <;>
    first | exact hu.1.symm | exact hu.2.symm | exact hv.1.symm | exact hv.2.symm

/-- The real and imaginary Cauchy columns of a complex physical mode. -/
def Solution.realPair {Q : ℝ → ℝ} (y : Solution Q) : BasisPair Q where
  u t := (y.u t).re
  v t := (y.u t).im
  du t := (y.du t).re
  dv t := (y.du t).im
  hu t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (y.hu t)
  hv t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (y.hu t)
  hdu t := by simpa [Function.comp_def, Complex.re_ofReal_mul] using
                Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (y.hdu t)
  hdv t := by simpa [Function.comp_def, Complex.im_ofReal_mul] using
                Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (y.hdu t)

theorem Solution.realPair_current {Q : ℝ → ℝ} (y : Solution Q) (x : ℝ) :
    y.realPair.current x = y.current x := by
  simp [Solution.realPair, Grating.SolutionPair.current, Solution.current, Complex.mul_im]
  ring

/-- A dimension-dependent constant controls the physical Euclidean operator norm
of every real two-by-two matrix by its largest entry. -/
def stateNormConstant : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, ‖Matrix.single i j (1 : ℝ)‖

theorem opNorm_le_stateNormConstant (Y : Mat) {B : ℝ} (hB : ∀ i j, |Y i j| ≤ B) :
    ‖Y‖ ≤ stateNormConstant * B := calc
  _ = ‖∑ i, ∑ j, Matrix.single i j (Y i j)‖ := congrArg _ (Matrix.matrix_eq_sum_single Y)
  _ ≤ ∑ i, ∑ j, ‖Matrix.single i j (Y i j)‖ := (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  _ ≤ ∑ i, ∑ j, ‖Matrix.single i j (1:ℝ)‖ * B := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have he : Matrix.single i j (Y i j) = Y i j • Matrix.single i j (1:ℝ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [he, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (hB i j) (norm_nonneg _)
  _ = _ := by simp [stateNormConstant, add_mul]

theorem Solution.norm_realPair_state {Q : ℝ → ℝ} (y : Solution Q) (x B : ℝ)
    (hu : ‖y.u x‖ ≤ B) (hv : ‖y.du x‖ ≤ B) :
    ‖y.realPair.state x‖ ≤ stateNormConstant * B := by
  apply opNorm_le_stateNormConstant
  intro i j
  fin_cases i <;> fin_cases j
  · exact (Complex.abs_re_le_norm _).trans hu
  · exact (Complex.abs_im_le_norm _).trans hu
  · exact (Complex.abs_re_le_norm _).trans hv
  · exact (Complex.abs_im_le_norm _).trans hv

/-- A hyperbolic library slab forces an exponential bound on the current of
every complex mode, including modes with zero current. -/
theorem current_le_of_matching_slab {q Q : ℝ → ℝ} {T a B g : ℝ} (hT : 0 < T) (n : ℕ)
    (heq : ∀ x ∈ Icc 0 ((n:ℝ)*T), Q (a+x) = q x)
    (hp : Function.Periodic q T) (s : BasisPair q) (hs : s.state 0 = 1) (y : Solution Q)
    (hg : 0 ≤ g) (htr : 2 + g/2 ≤ |(s.state T).trace|)
    (hu : ∀ x ∈ ({a, a+(n:ℝ)*T} : Set ℝ), ‖y.u x‖ ≤ B)
    (hv : ∀ x ∈ ({a, a+(n:ℝ)*T} : Set ℝ), ‖y.du x‖ ≤ B) (x : ℝ) :
    |y.current x| ≤ (stateNormConstant*B)^2 * Real.exp (-(n * Real.arcosh (1 + g/4))) := by
  rw [← y.realPair_current]
  apply Grating.repeated_block_current (s.state T) g _ n hg (s.det_state_one hs T) htr y.realPair
    a (a+(n:ℝ)*T) x (matching_slab_transfer hT n heq hp s hs y.realPair)
  rw [sq]
  have h₀ := y.norm_realPair_state a B (hu a (by simp)) (hv a (by simp))
  have h₁ := y.norm_realPair_state (a+(n:ℝ)*T) B (hu _ (by simp)) (hv _ (by simp))
  exact mul_le_mul h₁ h₀ (norm_nonneg _) ((norm_nonneg _).trans h₁)

end Maxwell.Hill
