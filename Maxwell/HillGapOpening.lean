import Maxwell.HillExistence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Maxwell.HillBand

/-! # Opening a Hill gap from a periodic real solution

Multiplying the solution u by exp(d ∫ u²) makes its multiplier exceed one.
The resulting coefficient is nonsingular even at the zeros of u.
-/
noncomputable section
namespace Maxwell.Hill
open MeasureTheory Set
open scoped ContDiff

/-- Exact coefficient that turns a real periodic mode into an exponentially growing mode. -/
def tiltedCoefficient (q u du : ℝ → ℝ) (d : ℝ) (x : ℝ) : ℝ :=
  q x + 4*d*u x*du x + d^2 * u x^4

theorem tiltedCoefficient_continuous {q u du : ℝ → ℝ} (hq : Continuous q)
    (hu : Continuous u) (hv : Continuous du) (d : ℝ) : Continuous (tiltedCoefficient q u du d) := by
  unfold tiltedCoefficient
  fun_prop

theorem tiltedCoefficient_periodic {q u du : ℝ → ℝ} {P : ℝ} (hq : Function.Periodic q P)
    (hu : Function.Periodic u P) (hv : Function.Periodic du P) (d : ℝ) :
    Function.Periodic (tiltedCoefficient q u du d) P := fun x => by
  simp only [tiltedCoefficient, hq x, hu x, hv x]

/-- The trace of the tilted monodromy exceeds two for every positive tilt amplitude. -/
theorem discriminant_tilted_gt_two {q u du : ℝ → ℝ} {P d : ℝ} (hP : 0 < P) (hd : 0 < d)
    (hq : Continuous q) (hper : Function.Periodic q P)
    (hu : ∀ x, HasDerivAt u (du x) x) (hv : ∀ x, HasDerivAt du (q x * u x) x)
    (hup : Function.Periodic u P) (hvp : Function.Periodic du P) (hzero : u 0 ≠ 0 ∨ du 0 ≠ 0) :
    2 < discriminant (tiltedCoefficient_continuous hq (continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt)
      (continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt) d) hP (tiltedCoefficient_periodic hper hup hvp d) := by
  let Q := tiltedCoefficient q u du d
  let I (x : ℝ) := ∫ s in (0 : ℝ)..x, u s ^ 2
  let w (x : ℝ) := Real.exp (d * I x)
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hvc : Continuous du := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hQc : Continuous Q := tiltedCoefficient_continuous hq huc hvc d
  have hQp : Function.Periodic Q P := tiltedCoefficient_periodic hper hup hvp d
  have hI (x : ℝ) : HasDerivAt I (u x ^ 2) x :=
    intervalIntegral.integral_hasDerivAt_right ((huc.pow 2).intervalIntegrable _ _)
      (huc.pow 2).aestronglyMeasurable.stronglyMeasurableAtFilter (huc.pow 2).continuousAt
  have hw (x : ℝ) : HasDerivAt w (w x * (d * u x^2)) x := ((hI x).const_mul d).exp
  let y (x : ℝ) := w x * u x
  let dy (x : ℝ) := w x * (du x + d * u x^3)
  have hy (x : ℝ) : HasDerivAt y (dy x) x := by
    convert (hw x).mul (hu x) using 1
    dsimp [dy]
    ring
  have hdy (x : ℝ) : HasDerivAt dy (Q x * y x) x := by
    convert (hw x).mul ((hv x).add (((hu x).pow 3).const_mul d)) using 1
    dsimp [Q, tiltedCoefficient, y]
    ring
  let sol : Solution Q :=
    { u := fun x => (y x : ℂ)
      du := fun x => (dy x : ℂ)
      hu := fun x => (hy x).ofReal_comp
      hdu := fun x => by simpa only [Complex.ofReal_mul] using (hdy x).ofReal_comp }
  have hIpos : 0 < I P := by
    apply intervalIntegral.integral_pos hP (huc.pow 2).continuousOn (fun x _ => sq_nonneg _)
    by_contra! h
    have hvanish (x : ℝ) (hx : x ∈ Icc 0 P) : u x = 0 := sq_eq_zero_iff.mp (le_antisymm (h x hx) (sq_nonneg _))
    have hmem : (0 : ℝ) ∈ Icc 0 P := ⟨le_rfl, hP.le⟩
    have hz : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (du 0) (Icc 0 P) 0 :=
      (hu 0).hasDerivWithinAt.congr_of_mem (fun x hx => (hvanish x hx).symm) hmem
    have hdz : du 0 = 0 := by simpa using (hz.derivWithin (uniqueDiffOn_Icc hP 0 hmem)).symm
    exact hzero.elim (fun hn => hn (hvanish 0 hmem)) (fun hn => hn hdz)
  have hwp : 1 < w P := Real.one_lt_exp_iff.mpr (mul_pos hd hIpos)
  have hw0 : w 0 = 1 := by simp [w, I]
  have huP : u P = u 0 := by simpa using hup 0
  have hvP : du P = du 0 := by simpa using hvp 0
  obtain ⟨b,hb⟩ := exists_normalized_pair hQc hP hQp
  have hstate : sol.state P = (w P : ℂ) • sol.state 0 := by
    funext j
    fin_cases j <;> simp [Solution.state, sol, y, dy, huP, hvP, hw0]
  have hne : sol.state 0 ≠ 0 := by
    intro h
    have hz := congrFun h 0
    have hvz := congrFun h 1
    have hval : u 0 = 0 := by simpa [Solution.state, sol, y, hw0] using hz
    have hdval : du 0 = 0 := by simpa [Solution.state, sol, dy, hw0, hval] using hvz
    exact hzero.elim (fun hn => hn hval) (fun hn => hn hdval)
  have hmul : IsMultiplier (b.state P) (w P : ℂ) :=
    ⟨sol.state 0, hne, (state_eq_transfer b hb sol P).symm.trans hstate⟩
  have hc := (multiplier_iff_characteristic _ _).mp hmul
  rw [b.det_state_one hb P] at hc
  have hr : w P ^ 2 - (b.state P).trace * w P + 1 = 0 := by exact_mod_cast hc
  rw [discriminant_eq_trace hQc hP hQp b hb]
  by_contra! ht
  nlinarith [mul_le_mul_of_nonneg_right ht (le_trans (by norm_num : (0:ℝ) ≤ 1) hwp.le),
    sq_pos_of_pos (sub_pos.mpr hwp)]

private theorem smooth_of_hill_system {q u du : ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hu : ∀ x, HasDerivAt u (du x) x) (hv : ∀ x, HasDerivAt du (q x * u x) x) :
    ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ du := by
  have hfu : Differentiable ℝ u := fun x => (hu x).differentiableAt
  have hfv : Differentiable ℝ du := fun x => (hv x).differentiableAt
  have H (n : ℕ) : ContDiff ℝ n u ∧ ContDiff ℝ n du := by
    induction n with
    | zero => exact ⟨contDiff_zero.mpr hfu.continuous, contDiff_zero.mpr hfv.continuous⟩
    | succ n ih =>
      have hn : (n : WithTop ℕ∞) ≠ ω := WithTop.coe_ne_top
      simp only [Nat.cast_succ, contDiff_succ_iff_deriv, hn, false_implies,
        true_and, show deriv u = du from funext fun x => (hu x).deriv,
        show deriv du = fun x => q x * u x from funext fun x => (hv x).deriv]
      exact ⟨⟨hfu,ih.2⟩,⟨hfv,(hq.of_le (WithTop.coe_le_coe.mpr le_top)).mul ih.1⟩⟩
  exact ⟨contDiff_infty.mpr (fun n => (H n).1), contDiff_infty.mpr (fun n => (H n).2)⟩

private theorem periodic_global_upper {P : ℝ} (hP : 0 < P) {f : ℝ → ℝ}
    (hc : Continuous f) (hp : Function.Periodic f P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, f x ≤ M := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P)).bddAbove_image hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  have hval : f x = f (toIcoMod hP 0 x) := by
    conv_lhs => rw [← toIcoMod_add_toIcoDiv_zsmul hP 0 x]
    exact hp.zsmul _ _
  rw [hval]
  exact (hB ⟨_, Ico_subset_Icc_self (toIcoMod_mem_Ico' hP x), rfl⟩).trans (le_max_left _ _)

private theorem discriminant_congr_coeff {P : ℝ} (hP : 0 < P) {f g : ℝ → ℝ} (h : f = g)
    (hf : Continuous f) (hg : Continuous g) (hp : Function.Periodic f P) (hgp : Function.Periodic g P) :
    discriminant hf hP hp = discriminant hg hP hgp := by subst g; rfl

/-- At either sign of nonzero coupling, an arbitrarily small smooth change in the
physical potential makes the discriminant strictly exceed two at the prescribed energy. -/
theorem exists_close_potential_of_periodic_mode {P c E ε : ℝ} (hP : 0 < P) (hc : c ≠ 0)
    (hε : 0 < ε) (W : ℝ → ℝ) (hW : ContDiff ℝ ∞ W) (hWp : Function.Periodic W P)
    (u du : ℝ → ℝ) (hu : ∀ x, HasDerivAt u (du x) x)
    (hv : ∀ x, HasDerivAt du ((c * W x - E) * u x) x)
    (hup : Function.Periodic u P) (hvp : Function.Periodic du P)
    (hzero : u 0 ≠ 0 ∨ du 0 ≠ 0) :
    ∃ (V : ℝ → ℝ) (hs : ContDiff ℝ ∞ V) (hp : Function.Periodic V P),
      (∀ x, |V x - W x| < ε) ∧ 2 < discriminant (q := fun x => c * V x - E)
        ((continuous_const.mul hs.continuous).sub continuous_const) hP (fun x => by simp only [hp x]) := by
  let q := fun x => c * W x - E
  have hq : ContDiff ℝ ∞ q := (contDiff_const.mul hW).sub contDiff_const
  have hqp : Function.Periodic q P := fun x => by simp only [q,hWp x]
  obtain ⟨hus,hvs⟩ := smooth_of_hill_system hq hu hv
  have huc := hus.continuous
  have hvc := hvs.continuous
  let b := fun x => 4 * u x * du x
  let a := fun x => u x ^ 4
  obtain ⟨M,hM,hm⟩ := periodic_global_upper hP (f := fun x => |b x| + a x)
    (by dsimp [a,b]; fun_prop) (fun x => by simp only [a,b,hup x,hvp x])
  let d := min 1 ((ε * |c| / 2) / (M+1))
  have hden : 0 < M + 1 := by linarith
  have hd : 0 < d := lt_min one_pos (div_pos (half_pos (mul_pos hε (abs_pos.mpr hc))) hden)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdM : d * (M+1) ≤ ε * |c| / 2 :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  let V := fun x => W x + (d*b x + d^2*a x)/c
  have hs : ContDiff ℝ ∞ V := by dsimp [V,b,a]; fun_prop
  have hp : Function.Periodic V P := fun x => by simp only [V,b,a,hWp x,hup x,hvp x]
  refine ⟨V,hs,hp,?_,?_⟩
  · intro x
    have ha : 0 ≤ a x := by dsimp [a]; positivity
    have hpow : d^2 ≤ d := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1)]
    have hsum : |d * b x + d^2 * a x| ≤ d * M := calc
      _ ≤ |d*b x| + |d^2*a x| := abs_add_le _ _
      _ = d*|b x| + d^2*a x := by rw [abs_mul,abs_of_pos hd,abs_of_nonneg (mul_nonneg (sq_nonneg _) ha)]
      _ ≤ d*(|b x| + a x) := by rw [mul_add]; linarith [mul_le_mul_of_nonneg_right hpow ha]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm x) hd.le
    rw [show V x - W x = (d*b x + d^2*a x)/c by dsimp [V]; ring, abs_div]
    apply (div_lt_iff₀ (abs_pos.mpr hc)).mpr
    nlinarith [mul_pos hε (abs_pos.mpr hc)]
  · have heq : (fun x => c * V x - E) = tiltedCoefficient q u du d := by
      funext x
      dsimp [V,q,a,b,tiltedCoefficient]
      field_simp
      ring
    rw [discriminant_congr_coeff hP heq _ (tiltedCoefficient_continuous hq.continuous huc hvc d) _
      (tiltedCoefficient_periodic hqp hup hvp d)]
    exact discriminant_tilted_gt_two hP hd hq.continuous hqp hu hv hup hvp hzero

end Maxwell.Hill
