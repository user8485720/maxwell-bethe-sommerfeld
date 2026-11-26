import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The cosine laminate in Section 4. All derivatives in the cell calculation
are with respect to an actual real argument. -/
noncomputable section
namespace Maxwell.ScalarTransfer

open Real
open scoped ContDiff

/-- Oscillation amplitude at one frozen spatial point. -/
def amplitude (c lam : ℝ) := √(1 - (lam / c)^2)

/-- A one-periodic factor of the scalar dielectric. -/
def factor (h t : ℝ) := 1 + h * cos (2 * π * t)

/-- Three factors in cyclic order, evaluated at their own coordinates. -/
def material (c hi hj hk ti tj tk : ℝ) :=
  c * factor hi ti * factor hj tj * factor hk tk

def sinePrimitive (h t : ℝ) := h * sin (2 * π * t) / (2 * π)

/-- A closed form of the electric cell potential. Here s = λᵢ/c. -/
def potential (s h t : ℝ) :=
  -(arctan (h * sin (2 * π * t) / (1 + s + h * cos (2 * π * t)))) / π

theorem factor_periodic (h : ℝ) : Function.Periodic (factor h) 1 := by
  intro t
  simp [factor, mul_add, cos_add_two_pi]

theorem potential_periodic (s h : ℝ) : Function.Periodic (potential s h) 1 := by
  intro t
  simp [potential, mul_add, cos_add_two_pi, sin_add_two_pi]

theorem potential_odd (s h t : ℝ) : potential s h (-t) = -potential s h t := by
  simp [potential, Real.arctan_neg, neg_div]

theorem factor_pos {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h < 1) (t : ℝ) :
    0 < factor h t := by
  have := mul_le_mul_of_nonneg_left (neg_one_le_cos (2 * π * t)) h₀
  unfold factor
  linarith

theorem amplitude_circle {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hle : lam ≤ c) :
    0 ≤ amplitude c lam ∧ amplitude c lam < 1 ∧
    (lam / c)^2 + (amplitude c lam)^2 = 1 := by
  have hp : 0 < lam / c := div_pos hlam hc
  have hq : lam / c ≤ 1 := (div_le_one hc).mpr hle
  have hs : 0 ≤ 1 - (lam / c)^2 := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hq)]
  have hs' := Real.sq_sqrt hs
  change 0 ≤ √_ ∧ √_ < 1 ∧ _
  exact ⟨Real.sqrt_nonneg _, by nlinarith [sq_pos_of_pos hp], by simpa [amplitude] using (show (lam / c)^2 + (√(1 - (lam / c)^2))^2 = 1 by linarith)⟩

theorem sinePrimitive_deriv (h t : ℝ) :
    HasDerivAt (sinePrimitive h) (factor h t - 1) t := by
  have ht := ((hasDerivAt_id t).const_mul (2 * π))
  convert ((ht.sin.const_mul h).div_const (2 * π)) using 1
  simp [factor]
  field_simp [pi_ne_zero]

private theorem phase_derivative_algebra {s h S C p : ℝ}
    (hcirc : s^2 + h^2 = 1) (htrig : S^2 + C^2 = 1)
    (hs : 0 < s) (hf : 0 < 1 + h*C) (hp : p ≠ 0) :
    -(1 / (1 + (h*S / (1+s+h*C))^2) *
      ((h*(C*(2*p))*(1+s+h*C) - h*S*(h*(-S*(2*p)))) / (1+s+h*C)^2)) / p
      = s/(1+h*C)-1 := by
  have hd : 0 < 1+s+h*C := by linarith
  have hsn : 1+s ≠ 0 := by linarith
  have hn : (1+s+h*C)^2 + (h*S)^2 = 2*(1+s)*(1+h*C) := by
    linear_combination hcirc + h^2 * htrig
  have hx : (1 + (h*S / (1+s+h*C))^2) =
      (2*(1+s)*(1+h*C))/(1+s+h*C)^2 := by
    field_simp [hd.ne']
    linear_combination hn
  rw [hx]
  field_simp [hp, hd.ne', hf.ne', hsn]
  ring_nf
  linear_combination (norm := ring_nf) -h^2 * htrig - hcirc

theorem potential_deriv {s h : ℝ} (hs : 0 < s) (h₀ : 0 ≤ h) (h₁ : h < 1)
    (hcirc : s^2 + h^2 = 1) (t : ℝ) :
    HasDerivAt (potential s h) (s / factor h t - 1) t := by
  have ht : HasDerivAt (fun x : ℝ => 2*π*x) (2*π) t := by
    simpa using (hasDerivAt_id t).const_mul (2*π)
  have hN := ht.sin.const_mul h
  have hD := (ht.cos.const_mul h).const_add (1+s)
  have hf := factor_pos h₀ h₁ t
  have hd : 1+s+h*cos (2*π*t) ≠ 0 := by unfold factor at hf; linarith
  have hder := (((hN.div hD hd).arctan.neg).div_const π)
  convert hder using 1
  exact (phase_derivative_algebra hcirc (sin_sq_add_cos_sq _) hs hf pi_ne_zero).symm

/-- The mean of the electric cell derivative vanishes on every full period. -/
theorem integral_electric_cell {s h : ℝ} (hs : 0 < s) (h₀ : 0 ≤ h) (h₁ : h < 1)
    (hcirc : s^2 + h^2 = 1) (a : ℝ) :
    (∫ t in a..(a+1), (s / factor h t - 1)) = 0 := by
  have hf : Continuous (factor h) := by unfold factor; fun_prop
  have hcont : Continuous (fun t => s / factor h t - 1) :=
    (continuous_const.div hf (fun t => (factor_pos h₀ h₁ t).ne')).sub continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => potential_deriv hs h₀ h₁ hcirc t) (hcont.intervalIntegrable _ _),
    potential_periodic s h a, sub_self]

/-- The active component of the fast curl of the explicit cyclic vector
potential λᵢ(pⱼ fₖ eₖ − pₖ eⱼ), written out in coordinates. -/
theorem fast_curl (lam hj hk tj tk : ℝ) :
    deriv (fun u => lam * (sinePrimitive hj u * factor hk tk)) tj -
    deriv (fun u => -(lam * sinePrimitive hk u)) tk =
      lam * (factor hj tj * factor hk tk - 1) := by
  have H : HasDerivAt (fun u => -(lam * sinePrimitive hk u)) (-(lam * (factor hk tk - 1))) tk :=
    ((sinePrimitive_deriv hk tk).const_mul lam).neg
  rw [(((sinePrimitive_deriv hj tj).mul_const (factor hk tk)).const_mul lam).deriv,
    H.deriv]
  ring

/-- The electric corrector flux equals the target component plus that fast curl. -/
theorem corrected_flux {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hle : lam ≤ c)
    (hj hk ti tj tk : ℝ) :
    material c (amplitude c lam) hj hk ti tj tk *
      (1 + deriv (potential (lam/c) (amplitude c lam)) ti) =
    lam + (deriv (fun u => lam * (sinePrimitive hj u * factor hk tk)) tj -
      deriv (fun u => -(lam * sinePrimitive hk u)) tk) := by
  obtain ⟨h₀,h₁,hcirc⟩ := amplitude_circle hc hlam hle
  rw [(potential_deriv (div_pos hlam hc) h₀ h₁ hcirc ti).deriv,
    fast_curl]
  unfold material
  field_simp [hc.ne', (factor_pos h₀ h₁ ti).ne']
  ring


/-- Frozen-point amplitude and absolute material bounds for the numerical seed recipe. -/
theorem seed_amplitude {v lam : ℝ} (hv : 0 < v) (hv' : v ≤ 1/100)
    (hlo : 1-3*v ≤ lam) (hhi : lam ≤ 1+3*v) :
    amplitude (1+6*v) lam ≤ (17/4)*√v ∧ amplitude (1+6*v) lam ≤ 1/2 := by
  let c := 1+6*v
  have hc : 0 < c := by dsimp [c]; linarith
  have hc' : 1 ≤ c := by dsimp [c]; linarith
  have hlam : 0 < lam := by linarith
  have hle : lam ≤ c := by dsimp [c]; linarith
  have H := amplitude_circle hc hlam hle
  have hlo' : 1-9*v ≤ lam/c := by
    apply (le_div_iff₀ hc).2
    dsimp [c]
    nlinarith [sq_nonneg v]
  have Hs : (amplitude c lam)^2 ≤ 18*v := by
    nlinarith [sq_nonneg (1-lam/c)]
  have hs := Real.sq_sqrt hv.le
  have hs' := Real.sqrt_nonneg v
  have hscale : amplitude c lam ≤ (17/4)*√v := by
    by_contra! he
    nlinarith [mul_self_lt_mul_self (by positivity : 0 ≤ (17/4)*√v) he]
  have ht : √v ≤ 1/10 := by nlinarith
  exact ⟨hscale, by nlinarith⟩

private theorem seed_factor {v lam : ℝ} (hv : 0 < v) (hv' : v ≤ 1/100)
    (hlo : 1-3*v ≤ lam) (hhi : lam ≤ 1+3*v) (t : ℝ) :
    |factor (amplitude (1+6*v) lam) t - 1| ≤ (17/4)*√v ∧
    1/2 ≤ factor (amplitude (1+6*v) lam) t ∧
    factor (amplitude (1+6*v) lam) t ≤ 3/2 := by
  obtain ⟨ha,hb⟩ := seed_amplitude hv hv' hlo hhi
  let h := amplitude (1+6*v) lam
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  have H : |factor h t - 1| ≤ h := by
    unfold factor
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hh]
    exact mul_le_of_le_one_right hh (abs_le.mpr ⟨neg_one_le_cos _, cos_le_one _⟩)
  obtain ⟨hl,hu⟩ := abs_le.mp H
  exact ⟨H.trans ha, by linarith, by linarith⟩

private theorem triple_contrast {a b d t : ℝ}
    (ha : |a-1| ≤ t) (hb : |b-1| ≤ t) (hd : |d-1| ≤ t)
    (hb₀ : 0 ≤ b) (hd₀ : 0 ≤ d) (hb₁ : b ≤ 3/2) (hd₁ : d ≤ 3/2) :
    |a*b*d - 1| ≤ 19/4*t := by
  have ht := (abs_nonneg _).trans ha
  have hbd := mul_le_mul hb₁ hd₁ hd₀ (by norm_num : (0:ℝ) ≤ 3/2)
  calc
    _ = |(a-1)*(b*d) + (b-1)*d + (d-1)| := by congr 1; ring
    _ ≤ |(a-1)*(b*d)| + |(b-1)*d| + |d-1| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ t*((3/2)*(3/2)) + t*(3/2) + t := by
      rw [abs_mul, abs_mul (b-1), abs_of_nonneg (mul_nonneg hb₀ hd₀), abs_of_nonneg hd₀]
      exact add_le_add (add_le_add (mul_le_mul ha hbd (mul_nonneg hb₀ hd₀) ht)
        (mul_le_mul hb hd₁ hd₀ ht)) hd
    _ = _ := by ring

/-- The explicit scalar coefficient lies in [1/8,4] and has contrast < 32√v,
at every slow point and for arbitrary independent fast coordinates. -/
theorem seed_contrast {v x y z : ℝ} (hv : 0 < v) (hv' : v ≤ 1/100)
    (hx : |x-1| ≤ 3*v) (hy : |y-1| ≤ 3*v) (hz : |z-1| ≤ 3*v)
    (ti tj tk : ℝ) :
    let c := 1+6*v
    let b := material c (amplitude c x) (amplitude c y) (amplitude c z) ti tj tk
    (1/8 ≤ b ∧ b ≤ 4) ∧ |b-1| < 32*√v := by
  dsimp only
  obtain ⟨hx₀,hx₁⟩ := abs_le.mp hx
  obtain ⟨hy₀,hy₁⟩ := abs_le.mp hy
  obtain ⟨hz₀,hz₁⟩ := abs_le.mp hz
  obtain ⟨ha,ha₀,ha₁⟩ := seed_factor hv hv' (by linarith : 1-3*v ≤ x) (by linarith) ti
  obtain ⟨hb,hb₀,hb₁⟩ := seed_factor hv hv' (by linarith : 1-3*v ≤ y) (by linarith) tj
  obtain ⟨hd,hd₀,hd₁⟩ := seed_factor hv hv' (by linarith : 1-3*v ≤ z) (by linarith) tk
  unfold material
  generalize factor _ ti = a at ha ha₀ ha₁ ⊢
  generalize factor _ tj = b at hb hb₀ hb₁ ⊢
  generalize factor _ tk = d at hd hd₀ hd₁ ⊢
  have hbpos : 0 ≤ b := by linarith
  have hdpos : 0 ≤ d := by linarith
  have hapos : 0 ≤ a := by linarith
  have hc : 0 ≤ 1+6*v := by linarith
  have hc₀ : 1 ≤ 1+6*v := by linarith
  have hc₁ : 1+6*v ≤ 106/100 := by linarith
  constructor
  · constructor
    · calc
        (1:ℝ)/8 = 1*(1/2)*(1/2)*(1/2) := by norm_num
        _ ≤ _ := by gcongr
    · calc
        _ ≤ (106/100)*(3/2)*(3/2)*(3/2) := by gcongr
        _ ≤ (4:ℝ) := by norm_num
  · have ht := triple_contrast ha hb hd hbpos hdpos hb₁ hd₁
    have H := mul_le_mul hc₁ ht (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 106/100)
    have hs := Real.sq_sqrt hv.le
    have hr := Real.sqrt_pos.mpr hv
    have hr₁ : √v ≤ 1 := by nlinarith
    have hvroot : v ≤ √v := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr₁)]
    calc
      _ = |(1+6*v)*(a*b*d-1)+6*v| := by congr 1; ring
      _ ≤ |(1+6*v)*(a*b*d-1)|+|6*v| := abs_add_le _ _
      _ < _ := by rw [abs_mul, abs_of_nonneg hc, abs_of_nonneg (by positivity : 0 ≤ 6*v)]; linarith

/-- The finite-scale contradiction after the Section 4 scalar residual and
dual resolvent estimates have been established. -/
theorem finite_scale_exclusion {β K T : ℝ} {L : ℕ}
    (hL : ⌊β*K*T⌋₊ + 1 ≤ L) : ¬ (1:ℝ) ≤ β*K*T/L := by
  have hstrict : β*K*T < (L:ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hL)
  have hLp : 0 < L := by omega
  exact not_le.mpr ((div_lt_one (by exact_mod_cast hLp)).mpr hstrict)


/-- Spatial coordinate chart. All norms on this three-dimensional space are equivalent. -/
abbrev Space := Fin 3 → ℝ

def axis (j : Fin 3) : Space := Pi.single j 1

def diagonalLift (L : ℝ) (u : Space × Space → ℝ) (x : Space) :=
  u (x, L • x)

/-- The physical derivative in one direction splits into slow and fast derivatives. -/
theorem diagonal_derivative (L : ℝ) (u : Space × Space → ℝ) (x d : Space)
    (hu : DifferentiableAt ℝ u (x,L • x)) :
    fderiv ℝ (diagonalLift L u) x d =
      fderiv ℝ u (x,L • x) (d,0) + L * fderiv ℝ u (x,L • x) (0,d) := by
  let A := fderiv ℝ u (x,L • x)
  have hdiag : HasFDerivAt (fun z : Space => (z,L • z))
      ((ContinuousLinearMap.id ℝ Space).prod (L • ContinuousLinearMap.id ℝ Space)) x :=
    (hasFDerivAt_id x).prodMk ((hasFDerivAt_id x).const_smul L)
  change fderiv ℝ (u ∘ (fun z : Space => (z,L • z))) x d = _
  rw [(hu.hasFDerivAt.comp x hdiag).fderiv]
  change A (d,L • d) = A (d,0) + L * A (0,d)
  have hpair : (d,L • d) = (d,0) + L • ((0,d) : Space × Space) := by
    ext <;> simp
  rw [hpair, map_add, map_smul]
  rfl

/-- One component of the two-scale pointwise identity, in cyclic
coordinates. The frozen flux equality is the cell problem. Both derivative
splittings are proved by the chain rule above. -/
theorem two_scale_component (L b lam : ℝ) (hL : L ≠ 0)
    (q pj pk : Space × Space → ℝ) (x : Space) (i j k : Fin 3) (ei : ℝ)
    (hq : DifferentiableAt ℝ q (x,L • x))
    (hpj : DifferentiableAt ℝ pj (x,L • x))
    (hpk : DifferentiableAt ℝ pk (x,L • x))
    (hcell : b * (ei + fderiv ℝ q (x,L • x) (0,axis i)) =
      lam*ei + (fderiv ℝ pk (x,L • x) (0,axis j) -
                fderiv ℝ pj (x,L • x) (0,axis k))) :
    b * (ei + L⁻¹ * fderiv ℝ (diagonalLift L q) x (axis i)) =
      lam*ei + L⁻¹ *
        (fderiv ℝ (diagonalLift L pk) x (axis j) -
         fderiv ℝ (diagonalLift L pj) x (axis k)) +
      L⁻¹ * (b * fderiv ℝ q (x,L • x) (axis i,0) -
        (fderiv ℝ pk (x,L • x) (axis j,0) -
         fderiv ℝ pj (x,L • x) (axis k,0))) := by
  rw [diagonal_derivative _ _ _ _ hq,
      diagonal_derivative _ _ _ _ hpk, diagonal_derivative _ _ _ _ hpj]
  field_simp [hL]
  linear_combination L * hcell

/-- One scalar coefficient on physical space at the chosen integer scale. -/
def scalar (c : ℝ) (lam : Fin 3 → Space → ℝ) (L : ℕ) (x : Space) :=
  c * ∏ i, factor (amplitude c (lam i x)) ((L:ℝ)*x i)

theorem scalar_range_contrast {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/100)
    (lam : Fin 3 → Space → ℝ) (hlam : ∀ i x, |lam i x-1| ≤ 3*v) (L : ℕ) (x : Space) :
    (1/8 ≤ scalar (1+6*v) lam L x ∧ scalar (1+6*v) lam L x ≤ 4) ∧
    |scalar (1+6*v) lam L x-1| < 32*√v := by
  simpa [scalar, material, Fin.prod_univ_three, mul_assoc] using
    seed_contrast hv hv' (hlam 0 x) (hlam 1 x) (hlam 2 x) (L*x 0) (L*x 1) (L*x 2)


/-- The slow amplitude is smooth whenever its defining square root has
strictly positive radicand. -/
theorem amplitude_smooth {c : ℝ} (hc : 0 < c) (lam : Space → ℝ)
    (hs : ContDiff ℝ ∞ lam) (hr : ∀ x, 0 < lam x ∧ lam x < c) :
    ContDiff ℝ ∞ (fun x => amplitude c (lam x)) := by
  have hq : ContDiff ℝ ∞ (fun x => 1 - (lam x / c)^2) := by fun_prop (disch := positivity)
  apply hq.sqrt
  intro x
  have hp := div_pos (hr x).1 hc
  have hu := (div_lt_one hc).mpr (hr x).2
  nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 1+lam x/c by linarith)]

/-- Smoothness across space holds for each finite oscillation scale. -/
theorem scalar_smooth {c : ℝ} (hc : 0 < c) (lam : Fin 3 → Space → ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c) (L : ℕ) :
    ContDiff ℝ ∞ (scalar c lam L) := by
  have hf (i : Fin 3) : ContDiff ℝ ∞ (fun x : Space =>
      factor (amplitude c (lam i x)) ((L:ℝ)*x i)) := by
    have hA := amplitude_smooth hc (lam i) (hs i) (hr i)
    unfold factor
    fun_prop
  unfold scalar
  fun_prop

/-- Any integer lattice translation that is a common period of the three
slow profiles remains a period of the physical scalar coefficient. -/
theorem scalar_periodic (c : ℝ) (lam : Fin 3 → Space → ℝ) (L : ℕ)
    (n : Fin 3 → ℤ) (hp : ∀ i, Function.Periodic (lam i) (fun j => (n j : ℝ))) :
    Function.Periodic (scalar c lam L) (fun j => (n j : ℝ)) := by
  intro x
  unfold scalar
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [hp i x]
  change factor _ ((L:ℝ) * (x i + (n i : ℝ))) = _
  rw [mul_add]
  simpa using ((factor_periodic (amplitude c (lam i x))).int_mul ((L:ℤ)*n i)) ((L:ℝ)*x i)


/-- The explicit arctangent representative has exactly the required zero mean. -/
theorem potential_mean_zero (s h a : ℝ) : (∫ t in a..(a+1), potential s h t) = 0 := by
  rw [(potential_periodic s h).intervalIntegral_add_eq a (-(1/2))]
  norm_num
  have he := intervalIntegral.integral_comp_neg (f := potential s h) (a := -(1/2)) (b := 1/2)
  simp only [potential_odd,intervalIntegral.integral_neg,neg_neg] at he
  linarith

/-- Harmonic mean of one cosine factor, established from its explicit primitive. -/
theorem reciprocal_mean {s h : ℝ} (hs : 0 < s) (h₀ : 0 ≤ h) (h₁ : h < 1)
    (hcirc : s^2 + h^2 = 1) (a : ℝ) :
    (∫ t in a..(a+1), (factor h t)⁻¹) = s⁻¹ := by
  have H := integral_electric_cell hs h₀ h₁ hcirc a
  have hf : Continuous (factor h) := by unfold factor; fun_prop
  have hratio : Continuous (fun t => s / factor h t) :=
    continuous_const.div hf (fun t => (factor_pos h₀ h₁ t).ne')
  rw [intervalIntegral.integral_sub (hratio.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const] at H
  simp only [add_sub_cancel_left, one_smul, div_eq_mul_inv, intervalIntegral.integral_const_mul] at H
  exact (eq_inv_of_mul_eq_one_right (by linarith : s * (∫ t in a..(a+1), (factor h t)⁻¹) = 1))

/-- Cartesian partial derivative on the periodic cell's cover. -/
def part (f : Space → ℝ) (i : Fin 3) (y : Space) :=
  fderiv ℝ f y (axis i)

def cellCurl (psi : Fin 3 → Space → ℝ) (i : Fin 3) (y : Space) :=
  part (psi (i+2)) (i+1) y - part (psi (i+1)) (i+2) y

/-- The manuscript's three vector-potential components with electric direction 0.
Cyclic relabeling of the slow and fast coordinates gives each other direction. -/
def cellPsi (lam hj hk : ℝ) : Fin 3 → Space → ℝ :=
  ![fun _ => 0, fun y => -(lam*sinePrimitive hk (y 2)),
    fun y => lam * (sinePrimitive hj (y 1) * factor hk (y 2))]

private theorem factor_deriv (h t : ℝ) :
    HasDerivAt (factor h) (h * (-sin (2*π*t) * (2*π))) t := by
  have ht : HasDerivAt (fun x : ℝ => 2*π*x) (2*π) t := by
    simpa using (hasDerivAt_id t).const_mul (2*π)
  exact (ht.cos.const_mul h).const_add 1

private theorem part_one_variable {f : ℝ → ℝ} {f' : ℝ}
    {y : Space} {i : Fin 3} (hf : HasDerivAt f f' (y i)) (k : Fin 3) :
    part (fun z => f (z i)) k y = f' * axis k i := by
  unfold part
  change fderiv ℝ (f ∘ (fun z : Space => z i)) y (axis k) = _
  rw [(hf.comp_hasFDerivAt y (hasFDerivAt_apply i y)).fderiv]
  rfl

theorem cell_curl_value (lam hj hk : ℝ) (i : Fin 3) (y : Space) :
    cellCurl (cellPsi lam hj hk) i y =
      lam * (factor hj (y 1)*factor hk (y 2)-1) * axis 0 i := by
  let dj := factor hj (y 1)-1
  let dk := factor hk (y 2)-1
  let df := hk * (-sin (2*π*y 2)*(2*π))
  have dj' := (sinePrimitive_deriv hj (y 1)).comp_hasFDerivAt (f := fun z : Space => z 1) y (hasFDerivAt_apply (𝕜 := ℝ) 1 y)
  have dk' := (sinePrimitive_deriv hk (y 2)).comp_hasFDerivAt (f := fun z : Space => z 2) y (hasFDerivAt_apply (𝕜 := ℝ) 2 y)
  have df' := (factor_deriv hk (y 2)).comp_hasFDerivAt (f := fun z : Space => z 2) y (hasFDerivAt_apply (𝕜 := ℝ) 2 y)
  have h₀ (k : Fin 3) : part (cellPsi lam hj hk 0) k y = 0 := by
    simp [cellPsi,part]
  have h₁ (k : Fin 3) : part (cellPsi lam hj hk 1) k y = -(lam*dk*axis k 2) := by
    unfold part
    change fderiv ℝ (fun z : Space => -(lam * sinePrimitive hk (z 2))) y (axis k) = _
    have exact_eq := ((dk'.const_mul lam).neg).fderiv
    rw [show (fun z : Space => -(lam*sinePrimitive hk (z 2))) = - (fun z : Space => lam*(sinePrimitive hk ∘ (fun z : Space => z 2)) z) from rfl, exact_eq]
    simp [dk, mul_assoc]
  have h₂ (k : Fin 3) : part (cellPsi lam hj hk 2) k y =
      lam*(sinePrimitive hj (y 1)*(df*axis k 2) + factor hk (y 2)*(dj*axis k 1)) := by
    unfold part
    let F := sinePrimitive hj ∘ (fun z : Space => z 1)
    let G := factor hk ∘ (fun z : Space => z 2)
    change fderiv ℝ (fun z => lam*(F*G) z) y (axis k) = _
    rw [((dj'.mul df').const_mul lam).fderiv]
    simp [df,dj, mul_assoc]
    ring
  fin_cases i <;> unfold cellCurl <;> norm_num [Fin.reduceFinMk] <;>
    simp [h₀,h₁,h₂, axis, dk,dj]
  ring

/-- The full frozen-cell identity for the physical scalar product and the
actual gradient and curl, including both vanishing transverse components. -/
theorem cell_flux_vector {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hle : lam ≤ c)
    (hj hk : ℝ) (i : Fin 3) (y : Space) :
    material c (amplitude c lam) hj hk (y 0) (y 1) (y 2) *
      (axis 0 i + part (fun z => potential (lam/c) (amplitude c lam) (z 0)) i y) =
      lam*axis 0 i + cellCurl (cellPsi lam hj hk) i y := by
  obtain ⟨h₀,h₁,hcirc⟩ := amplitude_circle hc hlam hle
  rw [part_one_variable (potential_deriv (div_pos hlam hc) h₀ h₁ hcirc (y 0)),
      cell_curl_value]
  fin_cases i <;> simp [axis, material]
  field_simp [hc.ne', (factor_pos h₀ h₁ (y 0)).ne']
  ring

def jointQ (c : ℝ) (lam : Fin 3 → Space → ℝ) (u : Space × Space) :=
  potential (lam 0 u.1 / c) (amplitude c (lam 0 u.1)) (u.2 0)

def jointPsi (c : ℝ) (lam : Fin 3 → Space → ℝ) (i : Fin 3) (u : Space × Space) :=
  cellPsi (lam 0 u.1) (amplitude c (lam 1 u.1)) (amplitude c (lam 2 u.1)) i u.2

private theorem fast_slice (u : Space × Space → ℝ) (x y : Space)
    (hu : DifferentiableAt ℝ u (x,y)) (k : Fin 3) :
    fderiv ℝ u (x,y) (0,axis k) = part (fun z => u (x,z)) k y := by
  unfold part
  change _ = fderiv ℝ (u ∘ (fun z : Space => (x,z))) y (axis k)
  rw [(hu.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)).fderiv]
  rfl

/-- Smoothness of the joint slow and fast corrector potentials. -/
theorem joint_smooth {c : ℝ} (hc : 0 < c) (lam : Fin 3 → Space → ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c) :
    ContDiff ℝ ∞ (jointQ c lam) ∧ ∀ i, ContDiff ℝ ∞ (jointPsi c lam i) := by
  have hA (i : Fin 3) : ContDiff ℝ ∞ (fun u : Space × Space => amplitude c (lam i u.1)) :=
    (amplitude_smooth hc _ (hs i) (hr i)).comp contDiff_fst
  have hLam (i : Fin 3) : ContDiff ℝ ∞ (fun u : Space × Space => lam i u.1) :=
    (hs i).comp contDiff_fst
  have hD (u : Space × Space) :
      1 + lam 0 u.1/c + amplitude c (lam 0 u.1)*cos (2*π*u.2 0) ≠ 0 := by
    obtain ⟨h₀,h₁,_⟩ := amplitude_circle hc (hr 0 u.1).1 (hr 0 u.1).2.le
    have hh := factor_pos h₀ h₁ (u.2 0)
    unfold factor at hh
    have := div_pos (hr 0 u.1).1 hc
    linarith
  constructor
  · unfold jointQ potential
    have hn : ContDiff ℝ ∞ (fun u : Space × Space =>
        amplitude c (lam 0 u.1) * sin (2*π*u.2 0)) := by fun_prop
    have hd : ContDiff ℝ ∞ (fun u : Space × Space =>
        1 + lam 0 u.1/c + amplitude c (lam 0 u.1)*cos (2*π*u.2 0)) := by
      fun_prop (disch := positivity)
    exact (((hn.div hd hD).arctan.neg).div contDiff_const (fun _ => pi_ne_zero))
  · intro i
    change ContDiff ℝ ∞ (fun u => jointPsi c lam i u)
    fin_cases i <;> simp [jointPsi,cellPsi,sinePrimitive,factor] <;> fun_prop (disch := positivity)

/-- The physical two-scale corrector equality for the explicit smooth dielectric.
All three output components are quantified. The displacement direction is the
first coordinate in the chosen cyclic ordering. -/
theorem physical_corrector {c : ℝ} (hc : 0 < c) (lam : Fin 3 → Space → ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (L : ℕ) (hL : 0 < L) (x : Space) (i : Fin 3) :
    let q := jointQ c lam
    let psi := jointPsi c lam
    let b := scalar c lam L x
    let y := (L:ℝ) • x
    b * (axis 0 i + (L:ℝ)⁻¹ * part (diagonalLift L q) i x) =
      lam 0 x * axis 0 i +
      (L:ℝ)⁻¹ * cellCurl (fun k => diagonalLift L (psi k)) i x +
      (L:ℝ)⁻¹ *
        (b * fderiv ℝ q (x,y) (axis i,0) -
          (fderiv ℝ (psi (i+2)) (x,y) (axis (i+1),0) -
           fderiv ℝ (psi (i+1)) (x,y) (axis (i+2),0))) := by
  obtain ⟨Hq,Hpsi⟩ := joint_smooth hc lam hs hr
  have hq := Hq.differentiable (by simp)
  have hpsi (k : Fin 3) := (Hpsi k).differentiable (by simp)
  let y : Space := (L:ℝ) • x
  apply two_scale_component (L:ℝ) (scalar c lam L x) (lam 0 x) (by exact_mod_cast hL.ne')
    (jointQ c lam) (jointPsi c lam (i+1)) (jointPsi c lam (i+2)) x i (i+1) (i+2)
    (axis 0 i) (hq _) (hpsi _ _) (hpsi _ _)
  rw [fast_slice _ _ _ (hq _), fast_slice _ _ _ (hpsi _ _), fast_slice _ _ _ (hpsi _ _)]
  have H := cell_flux_vector hc (hr 0 x).1 (hr 0 x).2.le
    (amplitude c (lam 1 x)) (amplitude c (lam 2 x)) i y
  simpa [jointQ,jointPsi,cellCurl,scalar,Fin.prod_univ_three,material,y,mul_assoc] using H

end Maxwell.ScalarTransfer
