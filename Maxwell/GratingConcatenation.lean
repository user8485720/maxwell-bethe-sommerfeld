import Maxwell.HillLibrary
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.Order.ToIntervalMod

/-! # Smooth concatenation of finitely many Hill profiles -/

noncomputable section
namespace Maxwell.Grating

open Filter Set
open scoped ContDiff Topology

/-- A common period of the finitely many integer-superperiod profiles. -/
def concatenationCommonPeriod {k : ℕ} (T : ℝ) (m : Fin k → ℕ) : ℝ :=
  ((∏ i, m i : ℕ) : ℝ) * T

/-- The length of the repeated concatenation, linear in the repeat count. -/
def concatenationPeriod {k : ℕ} (T : ℝ) (m : Fin k → ℕ) (n : ℕ) : ℝ :=
  ((k : ℝ) + 1) * ((n : ℝ) + 4) * concatenationCommonPeriod T m

/-- Beginning of the exact agreement slab for profile `i`. -/
def concatenationStart {k : ℕ} (T : ℝ) (m : Fin k → ℕ) (n : ℕ) (i : Fin k) : ℝ :=
  ((i.val : ℝ) * ((n : ℝ) + 4) + 2) * concatenationCommonPeriod T m

theorem concatenationCommonPeriod_pos {k : ℕ} {T : ℝ} (hT : 0 < T) (m : Fin k → ℕ)
    (hm : ∀ i, 0 < m i) : 0 < concatenationCommonPeriod T m := by
  have hprod : 0 < ∏ i, m i := Finset.prod_pos fun i _ => hm i
  exact mul_pos (by exact_mod_cast hprod) hT

theorem concatenationPeriod_pos {k : ℕ} {T : ℝ} (hT : 0 < T) (m : Fin k → ℕ)
    (hm : ∀ i, 0 < m i) (n : ℕ) : 0 < concatenationPeriod T m n := by
  have hQ := concatenationCommonPeriod_pos hT m hm
  unfold concatenationPeriod
  positivity

theorem concatenationPeriod_eq_nat_mul {k : ℕ} (T : ℝ) (m : Fin k → ℕ) (n : ℕ) :
    concatenationPeriod T m n = (((k+1) * (n+4) * ∏ i, m i : ℕ) : ℝ) * T := by
  simp [concatenationPeriod, concatenationCommonPeriod]
  ring

/-- Each exact slab of length `n * Q` contains an integer number of native periods. -/
theorem concatenationCommonPeriod_nat_mul {k : ℕ} {T : ℝ} (hT : 0 < T)
    (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) (i : Fin k) :
    ∃ d : ℕ, 0 < d ∧ concatenationCommonPeriod T m = (d : ℝ) * ((m i : ℝ) * T) := by
  obtain ⟨d, hd⟩ : m i ∣ ∏ j, m j := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  have he : concatenationCommonPeriod T m = (d : ℝ) * ((m i : ℝ) * T) := by
    rw [concatenationCommonPeriod, hd, Nat.cast_mul]
    ring
  refine ⟨d, Nat.pos_of_ne_zero ?_, he⟩
  intro h
  have hQ := concatenationCommonPeriod_pos hT m hm
  simp [he, h] at hQ

private def mask (r a b x : ℝ) : ℝ :=
  Real.smoothTransition ((x - (a - r)) / r) * Real.smoothTransition ((b + r - x) / r)

private theorem mask_smooth (r a b : ℝ) : ContDiff ℝ ∞ (mask r a b) := by
  apply ContDiff.mul
  · exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const r)
  · exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const r)

private theorem mask_bounds (r a b x : ℝ) : mask r a b x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

private theorem mask_zero_left {r a b x : ℝ} (hr : 0 < r) (hx : x ≤ a-r) :
    mask r a b x = 0 := by
  rw [mask, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) hr.le), zero_mul]

private theorem mask_zero_right {r a b x : ℝ} (hr : 0 < r) (hx : b+r ≤ x) :
    mask r a b x = 0 := by
  rw [mask, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) hr.le), mul_zero]

private theorem mask_one {r a b x : ℝ} (hr : 0 < r) (hx : x ∈ Icc a b) :
    mask r a b x = 1 := by
  rw [mask, Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).mpr (by linarith [hx.1])),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).mpr (by linarith [hx.2])), one_mul]

private theorem contDiff_periodized {P r : ℝ} (hP : 0 < P) (hr : 0 < r) (hrP : r ≤ P)
    (f : ℝ → ℝ) (hs : ContDiff ℝ ∞ f) (h₀ : ∀ x ≤ r, f x = 0)
    (h₁ : ∀ x, P-r ≤ x → f x = 0) :
    ContDiff ℝ ∞ (fun x => f (toIcoMod hP 0 x)) := by
  let F : ℝ → ℝ := fun x => f (toIcoMod hP 0 x)
  have hper : Function.Periodic F P := fun x =>
    congrArg f (toIcoMod_periodic hP 0 x)
  have hzero : ContDiffAt ℝ ∞ F 0 := by
    apply (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
    have hn : Ioo (-r) r ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hr) hr
    filter_upwards [hn] with x hx
    change f (toIcoMod hP 0 x) = 0
    by_cases h : 0 ≤ x
    · have hmem : x ∈ Ico (0 : ℝ) (0+P) := ⟨h, by linarith [hx.2]⟩
      rw [(toIcoMod_eq_self hP).mpr hmem]
      exact h₀ x hx.2.le
    · have hmem : x+P ∈ Ico (0 : ℝ) (0+P) := ⟨by linarith [hx.1], by linarith⟩
      rw [← toIcoMod_periodic hP 0 x, (toIcoMod_eq_self hP).mpr hmem]
      exact h₁ _ (by linarith [hx.1])
  have hloc (y : ℝ) (hy : y ∈ Ico (0 : ℝ) P) : ContDiffAt ℝ ∞ F y := by
    rcases hy.1.eq_or_lt with he | he
    · exact he ▸ hzero
    · apply hs.contDiffAt.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds he hy.2] with x hx
      change f (toIcoMod hP 0 x) = f x
      rw [(toIcoMod_eq_self hP).mpr ⟨hx.1.le, by simpa using hx.2⟩]
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let y := toIcoMod hP 0 x
  have hy : y ∈ Ico (0 : ℝ) P := toIcoMod_mem_Ico' hP x
  let z := toIcoDiv hP 0 x
  have hxy : x - z • P = y := by
    change x - toIcoDiv hP 0 x • P = toIcoMod hP 0 x
    rfl
  have he : ContDiffAt ℝ ∞ F (x - z • P) := hxy ▸ hloc y hy
  have hshift : ContDiffAt ℝ ∞ (fun w : ℝ => w - z • P) x := by fun_prop
  have hc := he.comp x hshift
  refine hc.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  change F w = F (w - z • P)
  simpa only [sub_eq_add_neg, neg_zsmul] using ((hper.zsmul (-z)) w).symm

/-- Smooth periodic concatenation of a finite family of profiles whose native
periods are integer multiples of the base period. Each exact slab starts in
the profile's original phase and contains an integer number of its periods. -/
theorem exists_smooth_periodic_concatenation {k : ℕ} {T ζ : ℝ} (hT : 0 < T) (hζ : 0 ≤ ζ)
    (W : ℝ → ℝ) (hW : ContDiff ℝ ∞ W) (hpW : Function.Periodic W T)
    (V : Fin k → ℝ → ℝ) (m : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (hV : ∀ i, ContDiff ℝ ∞ (V i)) (hpV : ∀ i, Function.Periodic (V i) ((m i : ℝ) * T))
    (hclose : ∀ i x, |V i x - W x| ≤ ζ) (n : ℕ) :
    ∃ U : ℝ → ℝ, ContDiff ℝ ∞ U ∧ Function.Periodic U (concatenationPeriod T m n) ∧
      (∀ x, |U x - W x| ≤ ζ) ∧
      ∀ i y, y ∈ Icc 0 ((n : ℝ) * concatenationCommonPeriod T m) →
        U (concatenationStart T m n i + y) = V i y := by
  classical
  let Q := concatenationCommonPeriod T m
  let P := concatenationPeriod T m n
  let a (i : Fin k) := concatenationStart T m n i
  let b (i : Fin k) := a i + (n : ℝ) * Q
  have hQ : 0 < Q := concatenationCommonPeriod_pos hT m hm
  have hP : 0 < P := by
    change 0 < ((k : ℝ) + 1) * ((n : ℝ) + 4) * Q
    positivity
  have hpQ (i : Fin k) : Function.Periodic (V i) Q := by
    obtain ⟨d, _, hd⟩ := concatenationCommonPeriod_nat_mul hT m hm i
    change Function.Periodic (V i) (concatenationCommonPeriod T m)
    rw [hd, ← nsmul_eq_mul]
    exact (hpV i).nsmul d
  have hpP : Function.Periodic W P := by
    let d : ℕ := (k+1) * (n+4) * ∏ i, m i
    have he : P = d • T := by
      rw [show P = concatenationPeriod T m n from rfl, concatenationPeriod_eq_nat_mul]
      exact (nsmul_eq_mul d T).symm
    rw [he]
    exact hpW.nsmul d
  have hQa (i : Fin k) : Q ≤ a i - Q := by
    change Q ≤ ((i.val : ℝ) * ((n : ℝ) + 4) + 2) * Q - Q
    nlinarith [mul_nonneg (by positivity : 0 ≤ (i.val : ℝ) * ((n : ℝ)+4)) hQ.le]
  have hQb (i : Fin k) : b i + Q ≤ P - Q := by
    have hk : (i.val : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have hi : (i.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast i.isLt.le
      linarith
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk
      (by positivity : 0 ≤ (n : ℝ)+4)) hQ.le
    change ((i.val : ℝ) * ((n : ℝ)+4)+2)*Q + (n : ℝ)*Q + Q ≤
      ((k : ℝ)+1)*((n : ℝ)+4)*Q-Q
    nlinarith only [hh]
  have hsep (i j : Fin k) (hji : j < i) : b j + Q ≤ a i - Q := by
    have hij : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hji
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hij
      (by positivity : 0 ≤ (n : ℝ)+4)) hQ.le
    change ((j.val : ℝ)*((n : ℝ)+4)+2)*Q + (n : ℝ)*Q + Q ≤
      ((i.val : ℝ)*((n : ℝ)+4)+2)*Q-Q
    nlinarith only [hh, hQ]
  let θ (i : Fin k) := mask Q (a i) (b i)
  let f (x : ℝ) := ∑ i, θ i x * (V i x - W x)
  have hf : ContDiff ℝ ∞ f :=
    ContDiff.sum fun i _ => (mask_smooth Q (a i) (b i)).mul ((hV i).sub hW)
  have hf₀ (x : ℝ) (hx : x ≤ Q) : f x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [show θ i x = 0 from mask_zero_left hQ (hx.trans (hQa i)), zero_mul]
  have hfP (x : ℝ) (hx : P-Q ≤ x) : f x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [show θ i x = 0 from mask_zero_right hQ ((hQb i).trans hx), zero_mul]
  have hother (x : ℝ) (i j : Fin k) (hi : θ i x ≠ 0) (hne : j ≠ i) : θ j x = 0 := by
    rcases lt_or_gt_of_ne hne with hj | hj
    · have hleft : a i - Q < x := lt_of_not_ge fun h => hi (mask_zero_left hQ h)
      exact mask_zero_right hQ ((hsep i j hj).trans hleft.le)
    · have hright : x < b i + Q := lt_of_not_ge fun h => hi (mask_zero_right hQ h)
      exact mask_zero_left hQ (hright.le.trans (hsep j i hj))
  have hsum (x : ℝ) (i : Fin k) (hi : θ i x ≠ 0) : f x = θ i x * (V i x - W x) := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      rw [hother x i j hi hji, zero_mul]
    · simp
  have hbound (x : ℝ) : |f x| ≤ ζ := by
    by_cases h : ∃ i, θ i x ≠ 0
    · obtain ⟨i, hi⟩ := h
      have hbnd := mask_bounds Q (a i) (b i) x
      rw [hsum x i hi, abs_mul, abs_of_nonneg hbnd.1]
      exact (mul_le_mul hbnd.2 (hclose i x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · push_neg at h
      simp [f, h, hζ]
  let U (x : ℝ) := W x + f (toIcoMod hP 0 x)
  have hQP : Q ≤ P := by
    change Q ≤ ((k : ℝ)+1)*((n : ℝ)+4)*Q
    have hk : 1 ≤ ((k : ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hn : 1 ≤ ((n : ℝ)+4) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul hk hn zero_le_one (by positivity)) hQ.le
    simpa only [one_mul] using hmul
  refine ⟨U, hW.add (contDiff_periodized hP hQ hQP f hf hf₀ hfP), ?_, ?_, ?_⟩
  · intro x
    change W (x+P) + f (toIcoMod hP 0 (x+P)) = W x + f (toIcoMod hP 0 x)
    rw [hpP x, toIcoMod_periodic hP 0 x]
  · intro x
    change |W x + f (toIcoMod hP 0 x) - W x| ≤ ζ
    rw [add_sub_cancel_left]
    exact hbound _
  · intro i y hy
    change U (a i+y) = V i y
    have hx : a i+y ∈ Icc (a i) (b i) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hxP : a i+y ∈ Ico (0 : ℝ) (0+P) :=
      ⟨by linarith [hQa i, hx.1], by linarith [hQb i, hx.2]⟩
    have ht : θ i (a i+y) = 1 := mask_one hQ hx
    have hne : θ i (a i+y) ≠ 0 := by rw [ht]; exact one_ne_zero
    change W (a i+y) + f (toIcoMod hP 0 (a i+y)) = V i y
    rw [(toIcoMod_eq_self hP).mpr hxP, hsum _ i hne, ht, one_mul]
    rw [show W (a i+y) + (V i (a i+y) - W (a i+y)) = V i (a i+y) by ring]
    let d : ℕ := i.val * (n+4) + 2
    have hd : a i = d • Q := by simp [a, concatenationStart, d, Q, nsmul_eq_mul]
    rw [hd, add_comm]
    exact ((hpQ i).nsmul d) y

end Maxwell.Grating
