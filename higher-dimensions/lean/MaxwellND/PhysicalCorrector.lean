import MaxwellND.ScalarCorrector

/-! The finite-scale electric and skew-flux correctors on real space. -/

noncomputable section

namespace MaxwellND.Physical

open scoped BigOperators ContDiff
open Maxwell.ScalarTransfer (amplitude amplitude_circle factor factor_pos factor_periodic
  potential potential_periodic sinePrimitive)

variable {n : ℕ}

abbrev X (n : ℕ) := FastSpace n
abbrev Joint (n : ℕ) := X n × X n
abbrev Diagonal (n : ℕ) := Fin n → X n → ℝ

def jointScalar (c : ℝ) (lam : Diagonal n) (u : Joint n) : ℝ :=
  fastScalar c (fun j => lam j u.1) u.2

def jointElectric (c : ℝ) (lam : Diagonal n) (e : Fin n) (u : Joint n) : ℝ :=
  fastPotential c (fun j => lam j u.1) e u.2

def jointSkew (c : ℝ) (lam : Diagonal n) (e j l : Fin n) (u : Joint n) : ℝ :=
  fastSkew (lam e u.1) (amplitude c ∘ fun i => lam i u.1) e j l u.2

def diagonalLift (L : ℝ) (f : Joint n → ℝ) (x : X n) : ℝ := f (x, L • x)

def scalar (c : ℝ) (lam : Diagonal n) (N : ℕ) : X n → ℝ :=
  diagonalLift N (jointScalar c lam)

def electricPotential (c : ℝ) (lam : Diagonal n) (N : ℕ) (e : Fin n) : X n → ℝ :=
  diagonalLift N (jointElectric c lam e)

def skewPotential (c : ℝ) (lam : Diagonal n) (N : ℕ) (e j l : Fin n) : X n → ℝ :=
  diagonalLift N (jointSkew c lam e j l)

def part (f : X n → ℝ) (j : Fin n) (x : X n) : ℝ :=
  fderiv ℝ f x (fastAxis j)

def jointResidual (c : ℝ) (lam : Diagonal n) (e l : Fin n) (u : Joint n) : ℝ :=
  jointScalar c lam u * fderiv ℝ (jointElectric c lam e) u (fastAxis l, 0) -
    ∑ j, fderiv ℝ (jointSkew c lam e j l) u (fastAxis j, 0)

def residual (c : ℝ) (lam : Diagonal n) (N : ℕ) (e l : Fin n) : X n → ℝ :=
  diagonalLift N (jointResidual c lam e l)

theorem skewPotential_antisymm (c : ℝ) (lam : Diagonal n) (N : ℕ)
    (e j l : Fin n) (x : X n) :
    skewPotential c lam N e j l x = -skewPotential c lam N e l j x :=
  fastSkew_antisymm _ _ _ _ _ _

private theorem jointAmplitude_smooth {c : ℝ} (hc : 0 < c) (lam : Diagonal n)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (i : Fin n) : ContDiff ℝ ∞ (fun u : Joint n => amplitude c (lam i u.1)) := by
  have hf := (hs i).comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Joint n → X n))
  have hrad : ContDiff ℝ ∞ (fun u : Joint n => 1 - (lam i u.1 / c)^2) := by
    fun_prop (disch := positivity)
  apply hrad.sqrt
  intro u
  have hp := div_pos (hr i u.1).1 hc
  have hu := (div_lt_one hc).mpr (hr i u.1).2
  nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 1+lam i u.1/c by linarith)]

theorem jointScalar_smooth {c : ℝ} (hc : 0 < c) (lam : Diagonal n)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c) :
    ContDiff ℝ ∞ (jointScalar c lam) := by
  have hf (i : Fin n) : ContDiff ℝ ∞
      (fun u : Joint n => factor (amplitude c (lam i u.1)) (u.2 i)) := by
    have := jointAmplitude_smooth hc lam hs hr i
    unfold factor
    fun_prop
  unfold jointScalar fastScalar fastFactors
  simp only [Function.comp_apply]
  fun_prop

theorem jointElectric_smooth {c : ℝ} (hc : 0 < c) (lam : Diagonal n)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (e : Fin n) : ContDiff ℝ ∞ (jointElectric c lam e) := by
  have hA := jointAmplitude_smooth hc lam hs hr e
  have hLam := (hs e).comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Joint n → X n))
  have hD (u : Joint n) :
      1 + lam e u.1/c + amplitude c (lam e u.1)*Real.cos (2*Real.pi*u.2 e) ≠ 0 := by
    obtain ⟨h₀,h₁,_⟩ := amplitude_circle hc (hr e u.1).1 (hr e u.1).2.le
    have hh := factor_pos h₀ h₁ (u.2 e)
    unfold factor at hh
    have := div_pos (hr e u.1).1 hc
    linarith
  unfold jointElectric fastPotential potential
  have hn : ContDiff ℝ ∞ (fun u : Joint n =>
      amplitude c (lam e u.1) * Real.sin (2*Real.pi*u.2 e)) := by fun_prop
  have hd : ContDiff ℝ ∞ (fun u : Joint n =>
      1 + lam e u.1/c + amplitude c (lam e u.1)*Real.cos (2*Real.pi*u.2 e)) := by
    fun_prop (disch := positivity)
  exact ((hn.div hd hD).arctan.neg).div contDiff_const (fun _ => Real.pi_ne_zero)

theorem jointSkew_smooth {c : ℝ} (hc : 0 < c) (lam : Diagonal n)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (e j l : Fin n) : ContDiff ℝ ∞ (jointSkew c lam e j l) := by
  have hA (i : Fin n) := jointAmplitude_smooth hc lam hs hr i
  have hLam := (hs e).comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Joint n → X n))
  have he (i : Fin n) : ContDiff ℝ ∞ (fun u : Joint n =>
      fastEntry (lam e u.1) (amplitude c ∘ fun r => lam r u.1) e i u.2) := by
    unfold fastEntry sinePrimitive fastFactors factor
    simp only [Function.comp_apply]
    fun_prop (disch := exact Real.pi_ne_zero)
  change ContDiff ℝ ∞ (fun u : Joint n =>
    fastSkew (lam e u.1) (amplitude c ∘ fun r => lam r u.1) e j l u.2)
  unfold fastSkew
  by_cases hj : j = e
  · by_cases hl : l = e
    · simpa only [if_pos hj, if_pos hl] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Joint n => (0 : ℝ)))
    · simpa only [if_pos hj, if_neg hl] using (he l).neg
  · by_cases hl : l = e
    · simpa only [if_neg hj, if_pos hl] using he j
    · simpa only [if_neg hj, if_neg hl] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Joint n => (0 : ℝ)))

theorem scalar_smooth {c : ℝ} (hc : 0 < c) (lam : Diagonal n)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (N : ℕ) : ContDiff ℝ ∞ (scalar c lam N) :=
  (jointScalar_smooth hc lam hs hr).comp (by fun_prop)

theorem electricPotential_smooth {c : ℝ} (hc : 0 < c) (lam : Diagonal n)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (N : ℕ) (e : Fin n) : ContDiff ℝ ∞ (electricPotential c lam N e) :=
  (jointElectric_smooth hc lam hs hr e).comp (by fun_prop)

theorem skewPotential_smooth {c : ℝ} (hc : 0 < c) (lam : Diagonal n)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (N : ℕ) (e j l : Fin n) : ContDiff ℝ ∞ (skewPotential c lam N e j l) :=
  (jointSkew_smooth hc lam hs hr e j l).comp (by fun_prop)

private theorem fast_slice (u : Joint n → ℝ) (x y : X n)
    (hu : DifferentiableAt ℝ u (x,y)) (k : Fin n) :
    fderiv ℝ u (x,y) (0,fastAxis k) = fastPartial (fun z => u (x,z)) k y := by
  have hcomp := hu.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
  change _ = fastPartial (u ∘ Prod.mk x) k y
  rw [fastPartial_eq_fderiv hcomp.differentiableAt k, hcomp.fderiv]
  rfl

theorem frozen_corrector {c : ℝ} (hc : 0 < c) (lam : Diagonal n)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (e l : Fin n) (x y : X n) :
    jointScalar c lam (x,y) *
      (fastAxis e l + fderiv ℝ (jointElectric c lam e) (x,y) (0,fastAxis l)) =
      lam e x * fastAxis e l +
        ∑ j, fderiv ℝ (jointSkew c lam e j l) (x,y) (0,fastAxis j) := by
  rw [fast_slice _ _ _ ((jointElectric_smooth hc lam hs hr e).differentiable (by simp) _) l]
  have hsum : (∑ j, fderiv ℝ (jointSkew c lam e j l) (x,y) (0,fastAxis j)) =
      ∑ j, fastPartial (fun z => jointSkew c lam e j l (x,z)) j y := by
    apply Finset.sum_congr rfl
    intro j _
    exact fast_slice _ _ _ ((jointSkew_smooth hc lam hs hr e j l).differentiable (by simp) _) j
  rw [hsum]
  exact fastScalar_flux hc (fun i => lam i x) (fun i => (hr i x).1)
    (fun i => (hr i x).2.le) e l y

private theorem diagonal_derivative (L : ℝ) (u : Joint n → ℝ) (x d : X n)
    (hu : DifferentiableAt ℝ u (x,L • x)) :
    fderiv ℝ (diagonalLift L u) x d =
      fderiv ℝ u (x,L • x) (d,0) + L * fderiv ℝ u (x,L • x) (0,d) := by
  let A := fderiv ℝ u (x,L • x)
  have hdiag : HasFDerivAt (fun z : X n => (z,L • z))
      ((ContinuousLinearMap.id ℝ (X n)).prod (L • ContinuousLinearMap.id ℝ (X n))) x :=
    (hasFDerivAt_id x).prodMk ((hasFDerivAt_id x).const_smul L)
  change fderiv ℝ (u ∘ (fun z : X n => (z,L • z))) x d = _
  rw [(hu.hasFDerivAt.comp x hdiag).fderiv]
  change A (d,L • d) = A (d,0) + L * A (0,d)
  have hpair : (d,L • d) = (d,0) + L • ((0,d) : Joint n) := by ext <;> simp
  rw [hpair, map_add, map_smul]
  rfl

private theorem scaled_part (N : ℕ) (hN : 0 < N) (u : Joint n → ℝ) (x : X n)
    (j : Fin n) (hu : DifferentiableAt ℝ u (x,(N:ℝ) • x)) :
    (N:ℝ)⁻¹ * part (diagonalLift N u) j x =
      (N:ℝ)⁻¹ * fderiv ℝ u (x,(N:ℝ) • x) (fastAxis j,0) +
        fderiv ℝ u (x,(N:ℝ) • x) (0,fastAxis j) := by
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold part
  rw [diagonal_derivative _ _ _ _ hu, mul_add, ← mul_assoc, inv_mul_cancel₀ hN', one_mul]

/-- At finite microfrequency the exact defect consists only of slow derivatives. -/
theorem axis_corrector {c : ℝ} (hc : 0 < c) (lam : Diagonal n)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (N : ℕ) (hN : 0 < N) (e l : Fin n) (x : X n) :
    scalar c lam N x *
      (fastAxis e l + (N:ℝ)⁻¹ * part (electricPotential c lam N e) l x) =
      lam e x * fastAxis e l +
        (N:ℝ)⁻¹ * (∑ j, part (skewPotential c lam N e j l) j x) +
        (N:ℝ)⁻¹ * residual c lam N e l x := by
  have hq := scaled_part N hN (jointElectric c lam e) x l
    ((jointElectric_smooth hc lam hs hr e).differentiable (by simp) _)
  have hs' (j : Fin n) := scaled_part N hN (jointSkew c lam e j l) x j
    ((jointSkew_smooth hc lam hs hr e j l).differentiable (by simp) _)
  have hsum := congrArg (fun f : Fin n → ℝ => ∑ j, f j) (funext hs')
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  unfold electricPotential skewPotential
  rw [hq, hsum]
  have hf := frozen_corrector hc lam hs hr e l x ((N:ℝ) • x)
  dsimp [scalar, residual, diagonalLift, jointResidual]
  linear_combination hf

/-- The polynomial contrast control carries over at every finite scale. -/
theorem scalar_weak_contrast {η : ℝ} (hη : 0 < η) (hη' : 6*η < 1) (lam : Diagonal n)
    (hlam : ∀ i x, |lam i x - 1| ≤ η) (N : ℕ) (x : X n) :
    0 < scalar (1+2*η) lam N x ∧
      |scalar (1+2*η) lam N x - 1| ≤
        max (1-(1+2*η)*(1-Real.sqrt (6*η))^n)
          ((1+2*η)*(1+Real.sqrt (6*η))^n-1) :=
  fastScalar_weak_contrast hη hη' (fun i => lam i x) (fun i => hlam i x) ((N:ℝ) • x)

/-- Translation by (P) times an integer lattice vector. -/
def lattice (P : ℝ) (m : Fin n → ℤ) : X n := fun i => P * (m i : ℝ)

def LatticePeriodic (P : ℝ) (f : X n → ℝ) : Prop :=
  ∀ m : Fin n → ℤ, Function.Periodic f (lattice P m)

private def shift (P : ℝ) (a b : Fin n → ℤ) : Joint n := (lattice P a, lattice 1 b)

private theorem sinePrimitive_periodic (h : ℝ) : Function.Periodic (sinePrimitive h) 1 := by
  intro t
  simp [sinePrimitive, mul_add, Real.sin_add_two_pi]

private theorem integer_shift {f : ℝ → ℝ} (hf : Function.Periodic f 1) (m : ℤ) (t : ℝ) :
    f (t + (m : ℝ)) = f t := by
  simpa only [zsmul_one, mul_one] using (hf.int_mul m) t

private theorem jointElectric_periodic {P : ℝ} (c : ℝ) (lam : Diagonal n)
    (hp : ∀ i, LatticePeriodic P (lam i)) (e : Fin n) (a b : Fin n → ℤ) :
    Function.Periodic (jointElectric c lam e) (shift P a b) := by
  intro u
  change potential (lam e (u.1 + lattice P a)/c)
    (amplitude c (lam e (u.1 + lattice P a))) (u.2 e + 1*(b e:ℝ)) = _
  rw [hp e a u.1, one_mul]
  exact integer_shift (potential_periodic _ _) _ _

private theorem jointScalar_periodic {P : ℝ} (c : ℝ) (lam : Diagonal n)
    (hp : ∀ i, LatticePeriodic P (lam i)) (a b : Fin n → ℤ) :
    Function.Periodic (jointScalar c lam) (shift P a b) := by
  intro u
  unfold jointScalar fastScalar
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change factor (amplitude c (lam i (u.1 + lattice P a))) (u.2 i + 1*(b i:ℝ)) = _
  rw [hp i a u.1, one_mul]
  exact integer_shift (factor_periodic _) _ _

private theorem jointSkew_periodic {P : ℝ} (c : ℝ) (lam : Diagonal n)
    (hp : ∀ i, LatticePeriodic P (lam i)) (e j l : Fin n) (a b : Fin n → ℤ) :
    Function.Periodic (jointSkew c lam e j l) (shift P a b) := by
  intro u
  have hslow : (fun i => lam i (u.1 + lattice P a)) = fun i => lam i u.1 :=
    funext (fun i => hp i a u.1)
  have he (r : Fin n) : fastEntry (lam e (u.1 + lattice P a))
      (amplitude c ∘ fun i => lam i (u.1 + lattice P a)) e r (u.2 + lattice 1 b) =
      fastEntry (lam e u.1) (amplitude c ∘ fun i => lam i u.1) e r u.2 := by
    rw [hp e a u.1, hslow]
    unfold fastEntry fastFactors
    have h₁ : sinePrimitive (amplitude c (lam r u.1)) ((u.2 + lattice 1 b) r) =
        sinePrimitive (amplitude c (lam r u.1)) (u.2 r) := by
      simpa [lattice] using integer_shift (sinePrimitive_periodic (amplitude c (lam r u.1))) (b r) (u.2 r)
    have h₂ : (∏ m ∈ fastPrefix e r,
        factor (amplitude c (lam m u.1)) ((u.2 + lattice 1 b) m)) =
        ∏ m ∈ fastPrefix e r, factor (amplitude c (lam m u.1)) (u.2 m) := by
      apply Finset.prod_congr rfl
      intro m _
      simpa [lattice] using integer_shift (factor_periodic (amplitude c (lam m u.1))) (b m) (u.2 m)
    simp only [Function.comp_apply, h₁, h₂]
  change fastSkew (lam e (u.1 + lattice P a))
    (amplitude c ∘ fun i => lam i (u.1 + lattice P a)) e j l (u.2 + lattice 1 b) = _
  by_cases hj : j = e <;> by_cases hl : l = e <;> simp [jointSkew, fastSkew, hj, hl, he]

private theorem diagonal_periodic {P : ℕ} {u : Joint n → ℝ}
    (hp : ∀ a b, Function.Periodic u (shift P a b)) (N : ℕ) :
    LatticePeriodic P (diagonalLift N u) := by
  intro a x
  have he : ((N:ℝ) • (x + lattice P a)) =
      (N:ℝ) • x + lattice 1 (fun j => (N:ℤ)*(P:ℤ)*a j) := by
    ext j
    simp [lattice]
    ring
  unfold diagonalLift
  rw [he]
  exact hp a (fun j => (N:ℤ)*(P:ℤ)*a j) (x, (N:ℝ) • x)

theorem scalar_periodic {P : ℕ} (c : ℝ) (lam : Diagonal n)
    (hp : ∀ i, LatticePeriodic P (lam i)) (N : ℕ) :
    LatticePeriodic P (scalar c lam N) :=
  diagonal_periodic (jointScalar_periodic c lam hp) N

theorem electricPotential_periodic {P : ℕ} (c : ℝ) (lam : Diagonal n)
    (hp : ∀ i, LatticePeriodic P (lam i)) (N : ℕ) (e : Fin n) :
    LatticePeriodic P (electricPotential c lam N e) :=
  diagonal_periodic (jointElectric_periodic c lam hp e) N

theorem skewPotential_periodic {P : ℕ} (c : ℝ) (lam : Diagonal n)
    (hp : ∀ i, LatticePeriodic P (lam i)) (N : ℕ) (e j l : Fin n) :
    LatticePeriodic P (skewPotential c lam N e j l) :=
  diagonal_periodic (jointSkew_periodic c lam hp e j l) N

private theorem periodic_fderiv {u : Joint n → ℝ} {a : Joint n}
    (h : Function.Periodic u a) : Function.Periodic (fderiv ℝ u) a := by
  intro x
  have he : (fun y => u (y + a)) = u := funext h
  simpa only [he] using (fderiv_comp_add_right (𝕜 := ℝ) (f := u) (x := x) a).symm

private theorem jointResidual_periodic {P : ℝ} (c : ℝ) (lam : Diagonal n)
    (hp : ∀ i, LatticePeriodic P (lam i)) (e l : Fin n) (a b : Fin n → ℤ) :
    Function.Periodic (jointResidual c lam e l) (shift P a b) := by
  intro u
  unfold jointResidual
  rw [jointScalar_periodic c lam hp a b u,
    periodic_fderiv (jointElectric_periodic c lam hp e a b) u]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [periodic_fderiv (jointSkew_periodic c lam hp e j l a b) u]

theorem residual_periodic {P : ℕ} (c : ℝ) (lam : Diagonal n)
    (hp : ∀ i, LatticePeriodic P (lam i)) (N : ℕ) (e l : Fin n) :
    LatticePeriodic P (residual c lam N e l) :=
  diagonal_periodic (jointResidual_periodic c lam hp e l) N

private theorem continuous_joint_partial {f : Joint n → ℝ}
    (hf : ContDiff ℝ ∞ f) (d : Joint n) : Continuous (fun u => fderiv ℝ f u d) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem jointResidual_continuous {c : ℝ} (hc : 0 < c) (lam : Diagonal n)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (e l : Fin n) : Continuous (jointResidual c lam e l) := by
  have h₁ := (jointScalar_smooth hc lam hs hr).continuous
  have h₂ := continuous_joint_partial (jointElectric_smooth hc lam hs hr e) (fastAxis l,0)
  have h₃ (j : Fin n) :=
    continuous_joint_partial (jointSkew_smooth hc lam hs hr e j l) (fastAxis j,0)
  unfold jointResidual
  fun_prop

private theorem floor_remainder (P x : ℝ) (hP : 0 < P) :
    0 ≤ x - P * (⌊x / P⌋ : ℝ) ∧ x - P * (⌊x / P⌋ : ℝ) ≤ P := by
  have hl := (le_div_iff₀ hP).mp (Int.floor_le (x / P))
  have hu := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (x / P))
  rw [add_mul, one_mul] at hu
  constructor <;> linarith

private theorem compact_bound {E : Type*} [NormedAddCommGroup E]
    {P : ℝ} (hP : 0 < P) (f : Joint n → E) (hf : Continuous f)
    (hp : ∀ a b, Function.Periodic f (shift P a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖f u‖ ≤ C := by
  let K := Set.Icc (0 : Joint n) ((fun _ => P), (fun _ => 1))
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact K).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun u => ?_⟩
  let a (i : Fin n) := ⌊u.1 i / P⌋
  let b (i : Fin n) := ⌊u.2 i / (1 : ℝ)⌋
  let w := u - shift P a b
  have hw₁ (i : Fin n) : 0 ≤ w.1 i ∧ w.1 i ≤ P := floor_remainder P (u.1 i) hP
  have hw₂ (i : Fin n) : 0 ≤ w.2 i ∧ w.2 i ≤ 1 := floor_remainder 1 (u.2 i) (by norm_num)
  have hw : w ∈ K :=
    ⟨⟨fun i => (hw₁ i).1, fun i => (hw₂ i).1⟩, ⟨fun i => (hw₁ i).2, fun i => (hw₂ i).2⟩⟩
  have he : w + shift P a b = u := sub_add_cancel _ _
  rw [← he, hp a b w]
  exact (hB w hw).trans (le_max_left _ _)

private theorem component_bounds {c : ℝ} (hc : 0 < c) (lam : Diagonal n)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    {P : ℕ} (hP : 0 < P) (hp : ∀ i, LatticePeriodic P (lam i)) (e j l : Fin n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ), 0 < N → ∀ x,
      |electricPotential c lam N e x| ≤ K ∧
      |skewPotential c lam N e j l x| ≤ K ∧
      |(N:ℝ)⁻¹ * part (electricPotential c lam N e) l x| ≤ K ∧
      |residual c lam N e l x| ≤ K := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hQ := jointElectric_smooth hc lam hs hr e
  obtain ⟨Q, hQ₀, hQb⟩ := compact_bound hPr _ hQ.continuous (jointElectric_periodic c lam hp e)
  obtain ⟨S, hS₀, hSb⟩ := compact_bound hPr _
    (jointSkew_smooth hc lam hs hr e j l).continuous (jointSkew_periodic c lam hp e j l)
  obtain ⟨R, hR₀, hRb⟩ := compact_bound hPr _
    (jointResidual_continuous hc lam hs hr e l) (jointResidual_periodic c lam hp e l)
  have hder (d : Joint n) : ∀ a b, Function.Periodic
      (fun u => fderiv ℝ (jointElectric c lam e) u d) (shift P a b) := by
    intro a b u
    exact congrArg (fun A : Joint n →L[ℝ] ℝ => A d)
      (periodic_fderiv (jointElectric_periodic c lam hp e a b) u)
  obtain ⟨A, hA₀, hAb⟩ := compact_bound hPr _
    (continuous_joint_partial hQ (fastAxis l,0)) (hder (fastAxis l,0))
  obtain ⟨F, hF₀, hFb⟩ := compact_bound hPr _
    (continuous_joint_partial hQ (0,fastAxis l)) (hder (0,fastAxis l))
  let K := Q + S + R + A + F
  refine ⟨K, by dsimp [K]; positivity, fun N hN x => ?_⟩
  let u : Joint n := (x, (N:ℝ) • x)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hinv : (N:ℝ)⁻¹ ≤ 1 := by simpa using inv_anti₀ (show (0 : ℝ) < 1 by norm_num) hN1
  have hsp : |(N:ℝ)⁻¹ * fderiv ℝ (jointElectric c lam e) u (fastAxis l,0)| ≤ A := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hNr.le)]
    exact ((mul_le_mul_of_nonneg_right hinv (abs_nonneg _)).trans_eq (one_mul _)).trans (hAb u)
  refine ⟨(hQb u).trans (by dsimp [K]; linarith),
    (hSb u).trans (by dsimp [K]; linarith), ?_, (hRb u).trans (by dsimp [K]; linarith)⟩
  unfold electricPotential
  rw [scaled_part N hN _ _ _ (hQ.differentiable (by simp) _)]
  exact ((abs_add_le _ _).trans (add_le_add hsp (hFb u))).trans (by dsimp [K]; linarith)

/-- The two potentials and scaled gradient have uniform bounds, and the
constitutive defect decays like (1/N). -/
theorem corrector_uniform {c : ℝ} (hc : 0 < c) (lam : Diagonal n)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    {P : ℕ} (hP : 0 < P) (hp : ∀ i, LatticePeriodic P (lam i)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (e j l : Fin n) (N : ℕ), 0 < N → ∀ x,
      |electricPotential c lam N e x| ≤ K ∧
      |skewPotential c lam N e j l x| ≤ K ∧
      |(N:ℝ)⁻¹ * part (electricPotential c lam N e) l x| ≤ K ∧
      |residual c lam N e l x| ≤ K ∧
      |scalar c lam N x * (fastAxis e l + (N:ℝ)⁻¹ *
        part (electricPotential c lam N e) l x) -
        (lam e x * fastAxis e l + (N:ℝ)⁻¹ *
          (∑ r, part (skewPotential c lam N e r l) r x))| ≤ K / (N:ℝ) := by
  choose C hC₀ hC using fun e j l => component_bounds hc lam hs hr hP hp e j l
  let K := ∑ e : Fin n, ∑ j : Fin n, ∑ l : Fin n, C e j l
  refine ⟨K, Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun l _ => hC₀ e j l, ?_⟩
  intro e j l N hN x
  have h₁ : C e j l ≤ ∑ i : Fin n, C e j i :=
    Finset.single_le_sum (f := C e j) (fun i _ => hC₀ e j i) (Finset.mem_univ l)
  have h₂ : (∑ i : Fin n, C e j i) ≤ ∑ r : Fin n, ∑ i : Fin n, C e r i :=
    Finset.single_le_sum (f := fun r => ∑ i : Fin n, C e r i)
      (fun r _ => Finset.sum_nonneg fun i _ => hC₀ e r i) (Finset.mem_univ j)
  have h₃ : (∑ r : Fin n, ∑ i : Fin n, C e r i) ≤ K :=
    Finset.single_le_sum (f := fun k => ∑ r : Fin n, ∑ i : Fin n, C k r i)
      (fun k _ => Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun i _ => hC₀ k r i)
      (Finset.mem_univ e)
  have hK := h₁.trans (h₂.trans h₃)
  obtain ⟨hq, hs', hgrad, hrb⟩ := hC e j l N hN x
  refine ⟨hq.trans hK, hs'.trans hK, hgrad.trans hK, hrb.trans hK, ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [axis_corrector hc lam hs hr N hN e l x, add_sub_cancel_left,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr hNr.le), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hrb.trans hK) (inv_nonneg.mpr hNr.le)

/-- The covariant derivative of a real periodic amplitude viewed as a
complex Bloch amplitude. The Bloch mode convention is `exp (I * k · x)`. -/
def covPart (k : X n) (f : X n → ℝ) (j : Fin n) (x : X n) : ℂ :=
  (part f j x : ℂ) + Complex.I * (k j * f x : ℝ)

private def waveCLM (k : X n) : X n →L[ℝ] ℝ :=
  ∑ j, k j • ContinuousLinearMap.proj j

private def exponent (k : X n) : X n →L[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM.comp (waveCLM k)

def phase (k x : X n) : ℂ := Complex.exp (exponent k x)

theorem phase_formula (k x : X n) :
    phase k x = Complex.exp (Complex.I * (∑ j, k j * x j : ℝ)) := by
  simp [phase, exponent, waveCLM, smul_eq_mul]

private theorem exponent_axis (k : X n) (j : Fin n) :
    exponent k (fastAxis j) = Complex.I * (k j : ℂ) := by
  have hsum : (∑ i, k i * fastAxis j i) = k j := by
    rw [Finset.sum_eq_single j]
    · simp [fastAxis]
    · intro i _ hi
      simp [fastAxis, hi]
    · simp
  simp [exponent, waveCLM, smul_eq_mul, hsum]

/-- The covariant derivative equals the actual coordinate derivative after
multiplication by the complex Bloch phase. -/
theorem covPart_gauge (k : X n) {f : X n → ℝ} {x : X n}
    (hf : DifferentiableAt ℝ f x) (j : Fin n) :
    fderiv ℝ (fun y => phase k y * (f y : ℂ)) x (fastAxis j) =
      phase k x * covPart k f j x := by
  have hp : HasFDerivAt (phase k) (phase k x • exponent k) x :=
    (exponent k).hasFDerivAt.cexp
  have hfc := Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  change fderiv ℝ (phase k * (Complex.ofRealCLM ∘ f)) x (fastAxis j) = _
  rw [(hp.mul hfc).fderiv]
  simp only [covPart, part, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, exponent_axis, Complex.ofRealCLM_apply,
    Function.comp_apply, Complex.ofReal_mul]
  ring

def blochResidual (c : ℝ) (lam : Diagonal n) (N : ℕ) (k : X n)
    (e l : Fin n) (x : X n) : ℂ :=
  (residual c lam N e l x : ℂ) + Complex.I *
    (scalar c lam N x * k l * electricPotential c lam N e x -
      (∑ j, k j * skewPotential c lam N e j l x) : ℝ)

/-- Exact covariant corrector identity on the spatial Bloch amplitudes. -/
theorem bloch_axis_corrector {c : ℝ} (hc : 0 < c) (lam : Diagonal n)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (N : ℕ) (hN : 0 < N) (k : X n) (e l : Fin n) (x : X n) :
    (scalar c lam N x : ℂ) *
      ((fastAxis e l : ℂ) + ((N:ℝ)⁻¹ : ℂ) * covPart k (electricPotential c lam N e) l x) =
      (lam e x : ℂ) * (fastAxis e l : ℂ) +
        ((N:ℝ)⁻¹ : ℂ) * (∑ j, covPart k (skewPotential c lam N e j l) j x) +
        ((N:ℝ)⁻¹ : ℂ) * blochResidual c lam N k e l x := by
  have h := congrArg Complex.ofReal (axis_corrector hc lam hs hr N hN e l x)
  push_cast [Complex.ofReal_sum] at h
  unfold covPart blochResidual
  push_cast [Complex.ofReal_sum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination h

/-- The covariant corrector error is uniformly (O(1/N)) over any
bounded box of Bloch momenta. -/
theorem bloch_corrector_uniform {c : ℝ} (hc : 0 < c) (lam : Diagonal n)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    {P : ℕ} (hP : 0 < P) (hp : ∀ i, LatticePeriodic P (lam i)) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : X n), (∀ i, |k i| ≤ κ) → ∀ (e l : Fin n) (N : ℕ),
      0 < N → ∀ x,
      ‖(scalar c lam N x : ℂ) *
        ((fastAxis e l : ℂ) + ((N:ℝ)⁻¹ : ℂ) * covPart k (electricPotential c lam N e) l x) -
        ((lam e x : ℂ) * (fastAxis e l : ℂ) +
          ((N:ℝ)⁻¹ : ℂ) * (∑ j, covPart k (skewPotential c lam N e j l) j x))‖
        ≤ C / (N:ℝ) := by
  obtain ⟨K, hK, hb⟩ := corrector_uniform hc lam hs hr hP hp
  obtain ⟨M, hM, hMb⟩ := compact_bound (show (0:ℝ) < P by exact_mod_cast hP) _
    (jointScalar_smooth hc lam hs hr).continuous (jointScalar_periodic c lam hp)
  let C := K + M*κ*K + (n:ℝ)*(κ*K)
  refine ⟨C, by dsimp [C]; positivity, fun k hk e l N hN x => ?_⟩
  have hs' : |scalar c lam N x| ≤ M := hMb (x,(N:ℝ) • x)
  obtain ⟨hq, _, _, hR, _⟩ := hb e l l N hN x
  have he : |scalar c lam N x * k l * electricPotential c lam N e x| ≤ M*κ*K := by
    rw [abs_mul, abs_mul]
    gcongr
    exact hk l
  have hsum : |∑ j, k j * skewPotential c lam N e j l x| ≤ (n:ℝ)*(κ*K) := by
    calc
      _ ≤ ∑ j, |k j * skewPotential c lam N e j l x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, κ*K := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hk j) (hb e j l N hN x).2.1 (abs_nonneg _) hκ
      _ = _ := by simp [nsmul_eq_mul]
  have hres : ‖blochResidual c lam N k e l x‖ ≤ C := by
    unfold blochResidual
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    simpa only [C, add_assoc] using add_le_add hR ((abs_sub _ _).trans (add_le_add he hsum))
  have hNr : (0:ℝ) ≤ N := Nat.cast_nonneg _
  rw [bloch_axis_corrector hc lam hs hr N hN k e l x, add_sub_cancel_left,
    norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hNr), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hres (inv_nonneg.mpr hNr)

/-- Covariant differentiation of a complex periodic amplitude. -/
def covD (k : X n) (f : X n → ℂ) (j : Fin n) (x : X n) : ℂ :=
  fderiv ℝ f x (fastAxis j) + Complex.I * (k j : ℂ) * f x

@[simp] theorem norm_phase (k x : X n) : ‖phase k x‖ = 1 := by
  simp [phase_formula, Complex.norm_exp]

/-- Modulating a corrector by a plane adds that plane's momentum in the gauge derivative. -/
theorem covD_phase_real (k p : X n) {f : X n → ℝ} {x : X n}
    (hf : DifferentiableAt ℝ f x) (j : Fin n) :
    covD k (fun y => phase p y * (f y : ℂ)) j x =
      phase p x * covPart (k+p) f j x := by
  unfold covD
  rw [covPart_gauge p hf j]
  simp only [covPart, Pi.add_apply, Complex.ofReal_mul, Complex.ofReal_add]
  ring

/-- Exact plane-corrector identity in one source direction. The correction
potentials carry the same Fourier plane as the incident electric field. -/
theorem plane_axis_corrector {c : ℝ} (hc : 0 < c) (lam : Diagonal n)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (N : ℕ) (hN : 0 < N) (k p : X n) (e l : Fin n) (x : X n) :
    (scalar c lam N x : ℂ) *
      (phase p x * (fastAxis e l : ℂ) + ((N:ℝ)⁻¹ : ℂ) *
        covD k (fun y => phase p y * (electricPotential c lam N e y : ℂ)) l x) =
      phase p x * (lam e x : ℂ) * (fastAxis e l : ℂ) +
        ((N:ℝ)⁻¹ : ℂ) * (∑ j,
          covD k (fun y => phase p y * (skewPotential c lam N e j l y : ℂ)) j x) +
        phase p x * ((N:ℝ)⁻¹ : ℂ) * blochResidual c lam N (k+p) e l x := by
  rw [covD_phase_real k p ((electricPotential_smooth hc lam hs hr N e).differentiable (by simp) x)]
  have hh (j : Fin n) := covD_phase_real k p
    ((skewPotential_smooth hc lam hs hr N e j l).differentiable (by simp) x) j
  simp_rw [hh, ← Finset.mul_sum]
  linear_combination phase p x * bloch_axis_corrector hc lam hs hr N hN (k+p) e l x

/-- The error bound is also uniform after modulating by any fixed Fourier plane. -/
theorem plane_corrector_uniform {c : ℝ} (hc : 0 < c) (lam : Diagonal n)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    {P : ℕ} (hP : 0 < P) (hp : ∀ i, LatticePeriodic P (lam i))
    (p : X n) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : X n), (∀ i, |k i| ≤ κ) → ∀ (e l : Fin n) (N : ℕ),
      0 < N → ∀ x,
        ‖(scalar c lam N x : ℂ) *
          (phase p x * (fastAxis e l : ℂ) + ((N:ℝ)⁻¹ : ℂ) *
            covD k (fun y => phase p y * (electricPotential c lam N e y : ℂ)) l x) -
          (phase p x * (lam e x : ℂ) * (fastAxis e l : ℂ) +
            ((N:ℝ)⁻¹ : ℂ) * (∑ j,
              covD k (fun y => phase p y * (skewPotential c lam N e j l y : ℂ)) j x))‖
          ≤ C / (N:ℝ) := by
  let pB := ∑ i, |p i|
  have hpB : 0 ≤ pB := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨C, hC, hb⟩ := bloch_corrector_uniform hc lam hs hr hP hp (add_nonneg hκ hpB)
  refine ⟨C, hC, fun k hk e l N hN x => ?_⟩
  have hkp (i : Fin n) : |(k+p) i| ≤ κ+pB :=
    (abs_add_le _ _).trans (add_le_add (hk i)
      (Finset.single_le_sum (f := fun j => |p j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)))
  rw [covD_phase_real k p ((electricPotential_smooth hc lam hs hr N e).differentiable (by simp) x)]
  have hh (j : Fin n) := covD_phase_real k p
    ((skewPotential_smooth hc lam hs hr N e j l).differentiable (by simp) x) j
  simp_rw [hh, ← Finset.mul_sum]
  let defect : ℂ := (scalar c lam N x : ℂ) *
      ((fastAxis e l : ℂ) + ((N:ℝ)⁻¹ : ℂ) * covPart (k+p) (electricPotential c lam N e) l x) -
      ((lam e x : ℂ) * (fastAxis e l : ℂ) + ((N:ℝ)⁻¹ : ℂ) *
        ∑ j, covPart (k+p) (skewPotential c lam N e j l) j x)
  calc
    _ = ‖phase p x * defect‖ := by congr 1; dsimp [defect]; ring
    _ = ‖defect‖ := by rw [norm_mul, norm_phase, one_mul]
    _ ≤ _ := hb (k+p) hkp e l N hN x

/-- The Fourier plane at an integer lattice index in a cell of side (P). -/
def planeMomentum (P : ℝ) (m : Fin n → ℤ) : X n :=
  fun j => (2*Real.pi/P) * m j

theorem phase_add (k x a : X n) : phase k (x+a) = phase k x * phase k a := by
  simp [phase, Complex.exp_add]

theorem plane_periodic {P : ℝ} (hP : P ≠ 0) (m a : Fin n → ℤ) :
    Function.Periodic (phase (planeMomentum P m)) (lattice P a) := by
  intro x
  rw [phase_add]
  have htot : (∑ j, planeMomentum P m j * lattice P a j) =
      2*Real.pi * ((∑ j, m j*a j : ℤ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold planeMomentum lattice
    field_simp
  rw [phase_formula _ (lattice P a), htot]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  rw [show Complex.I * (2 * (Real.pi : ℂ) * ↑(∑ j, m j*a j : ℤ)) =
    (↑(∑ j, m j*a j : ℤ) : ℂ) * (2 * (Real.pi:ℂ) * Complex.I) by ring,
    Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

end MaxwellND.Physical

#print axioms MaxwellND.Physical.corrector_uniform
#print axioms MaxwellND.Physical.bloch_corrector_uniform
#print axioms MaxwellND.Physical.plane_corrector_uniform
