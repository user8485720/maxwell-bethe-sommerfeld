import Maxwell.Hill
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Algebra.Order.ToIntervalMod

/-! # Existence of the normalized Hill fundamental pair -/

noncomputable section

namespace Maxwell.Hill

open Set Filter
open scoped NNReal Topology

private def field (q : ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, q t * x.1)

private theorem field_lipschitz {q : ℝ → ℝ} {K : ℝ≥0}
    (hK : 1 ≤ K) (hq : ∀ t, ‖q t‖ ≤ K) (t : ℝ) :
    LipschitzWith K (field q t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  change max ‖x.2-y.2‖ ‖q t*x.1-q t*y.1‖ ≤ (K : ℝ) * max ‖x.1-y.1‖ ‖x.2-y.2‖
  apply max_le
  · have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    exact (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) hK')
  · rw [← mul_sub, norm_mul]
    exact mul_le_mul (hq t) (le_max_left _ _) (norm_nonneg _) K.coe_nonneg

private theorem localFlow {q : ℝ → ℝ} (hq : Continuous q) {K : ℝ≥0}
    (hK : 1 ≤ K) (hbound : ∀ t, ‖q t‖ ≤ K) {e : ℝ} (he : 0 < e)
    (heK : 2 * (K : ℝ) * e ≤ 1) (a : ℝ) (v : ℝ × ℝ) :
    ∃ f : ℝ → ℝ × ℝ, f a = v ∧
      ∀ t ∈ Icc (a-e) (a+e), HasDerivWithinAt f (field q t (f t)) (Icc (a-e) (a+e)) t := by
  let r : ℝ≥0 := ‖v‖₊ + 1
  let L : ℝ≥0 := 2 * K * r
  let t₀ : Icc (a-e) (a+e) := ⟨a, by constructor <;> linarith⟩
  have hlip := field_lipschitz hK hbound
  have h : IsPicardLindelof (field q) t₀ v r 0 L K := by
    constructor
    · exact fun t _ => (hlip t).lipschitzOnWith
    · intro x _
      exact (continuous_const.prodMk (hq.mul continuous_const)).continuousOn
    · intro t _ x hx
      have h₁ := (hlip t).dist_le_mul x 0
      have hzero : field q t 0 = 0 := by simp [field]
      rw [hzero, dist_zero_right, dist_zero_right] at h₁
      have hx' : ‖x-v‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hv : ‖v‖ ≤ r := by simp [r]
      have hx'' : ‖x‖ ≤ 2 * (r : ℝ) := by
        calc
          ‖x‖ = ‖(x-v)+v‖ := by rw [sub_add_cancel]
          _ ≤ ‖x-v‖ + ‖v‖ := norm_add_le _ _
          _ ≤ 2 * (r : ℝ) := by linarith
      change ‖field q t x‖ ≤ (2 * (K : ℝ)) * r
      exact h₁.trans (by calc
        (K : ℝ) * ‖x‖ ≤ (K : ℝ) * (2 * (r : ℝ)) := mul_le_mul_of_nonneg_left hx'' K.coe_nonneg
        _ = (2 * (K : ℝ)) * r := by ring)
    · change ((2 * (K : ℝ)) * r) * max (a + e - a) (a - (a-e)) ≤ (r : ℝ) - 0
      rw [show a + e - a = e by ring, show a - (a-e) = e by ring, max_self, sub_zero]
      calc
        (2 * (K : ℝ) * r) * e = (2 * (K : ℝ) * e) * r := by ring
        _ ≤ 1 * (r : ℝ) := mul_le_mul_of_nonneg_right heK r.coe_nonneg
        _ = r := one_mul _
  exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private theorem glueFlow {q : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {f g : ℝ → ℝ × ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (field q t (f t)) (Icc a b) t)
    (hg : ∀ t ∈ Icc b c, HasDerivWithinAt g (field q t (g t)) (Icc b c) t)
    (hfg : f b = g b) :
    ∃ w : ℝ → ℝ × ℝ, EqOn w f (Icc a b) ∧ EqOn w g (Icc b c) ∧
      ∀ t ∈ Icc a c, HasDerivWithinAt w (field q t (w t)) (Icc a c) t := by
  let w := fun t => if t ≤ b then f t else g t
  have hwl : EqOn w f (Icc a b) := fun t ht => if_pos ht.2
  have hwr : EqOn w g (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with he | he
    · subst t
      simpa [w] using hfg
    · exact if_neg he.not_ge
  refine ⟨w, hwl, hwr, fun t ht => ?_⟩
  rcases lt_trichotomy t b with hl | hm | hr
  · have hmem : t ∈ Icc a b := ⟨ht.1, hl.le⟩
    rw [hwl hmem]
    apply ((hf t hmem).congr_of_mem hwl hmem).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hl)] with u hu hu'
    exact ⟨hu.1, hu'.le⟩
  · subst t
    have hlmem : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have hrmem : b ∈ Icc b c := ⟨le_rfl, hbc⟩
    have hdl := ((hf b hlmem).congr_of_mem hwl hlmem).congr_deriv
      (congrArg (field q b) (hwl hlmem).symm)
    have hdr := ((hg b hrmem).congr_of_mem hwr hrmem).congr_deriv
      (congrArg (field q b) (hwr hrmem).symm)
    simpa only [Icc_union_Icc_eq_Icc hab hbc] using hdl.union hdr
  · have hmem : t ∈ Icc b c := ⟨hr.le, ht.2⟩
    rw [hwr hmem]
    apply ((hg t hmem).congr_of_mem hwr hmem).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr)] with u hu hu'
    exact ⟨hu'.le, hu.2⟩

private theorem flowOnIntervals {q : ℝ → ℝ} (hq : Continuous q) {K : ℝ≥0}
    (hK : 1 ≤ K) (hbound : ∀ t, ‖q t‖ ≤ K) {e : ℝ} (he : 0 < e)
    (heK : 2 * (K : ℝ) * e ≤ 1) (v : ℝ × ℝ) (n : ℕ) :
    ∃ f : ℝ → ℝ × ℝ, f 0 = v ∧
      ∀ t ∈ Icc (-((n+1 : ℝ)*e)) ((n+1 : ℝ)*e),
        HasDerivWithinAt f (field q t (f t)) (Icc (-((n+1 : ℝ)*e)) ((n+1 : ℝ)*e)) t := by
  induction n with
  | zero => simpa using localFlow hq hK hbound he heK 0 v
  | succ n ih =>
    obtain ⟨f, hf₀, hf⟩ := ih
    set R : ℝ := (n + 1 : ℝ) * e
    have hR : 0 ≤ R := by dsimp [R]; positivity
    obtain ⟨l, hl₀, hl⟩ := localFlow hq hK hbound he heK (-R) (f (-R))
    obtain ⟨r, hr₀, hr⟩ := localFlow hq hK hbound he heK R (f R)
    have hleft : ∀ t ∈ Icc (-R-e) (-R),
        HasDerivWithinAt l (field q t (l t)) (Icc (-R-e) (-R)) t :=
      fun t ht => (hl t ⟨ht.1, by linarith [ht.2]⟩).mono
        (Icc_subset_Icc_right (by linarith))
    have hright : ∀ t ∈ Icc R (R+e),
        HasDerivWithinAt r (field q t (r t)) (Icc R (R+e)) t :=
      fun t ht => (hr t ⟨by linarith [ht.1], ht.2⟩).mono
        (Icc_subset_Icc_left (by linarith))
    obtain ⟨g, -, hg₀, hg⟩ :=
      glueFlow (show -R-e ≤ -R by linarith) (by linarith) hleft hf hl₀
    obtain ⟨w, hw₀, -, hw⟩ :=
      glueFlow (show -R-e ≤ R by linarith) (by linarith) hg hright
        ((hg₀ ⟨by linarith, le_rfl⟩).trans hr₀.symm)
    have h0 : w 0 = v :=
      (hw₀ ⟨by linarith, hR⟩).trans ((hg₀ ⟨by linarith, hR⟩).trans hf₀)
    have hR' : (↑(n+1 : ℕ) + 1 : ℝ) * e = R + e := by push_cast; dsimp [R]; ring
    rw [hR', show -(R+e) = -R-e by ring]
    exact ⟨w, h0, hw⟩

private theorem globalFlow {q : ℝ → ℝ} (hq : Continuous q) {K : ℝ≥0}
    (hK : 1 ≤ K) (hbound : ∀ t, ‖q t‖ ≤ K) (v : ℝ × ℝ) :
    ∃ f : ℝ → ℝ × ℝ, f 0 = v ∧ ∀ t, HasDerivAt f (field q t (f t)) t := by
  let e : ℝ := (2 * (K : ℝ))⁻¹
  have hKr : (0 : ℝ) < K := by
    exact_mod_cast (zero_lt_one.trans_le hK)
  have he : 0 < e := inv_pos.mpr (mul_pos two_pos hKr)
  have heK : 2 * (K : ℝ) * e ≤ 1 := by
    dsimp [e]
    rw [mul_inv_cancel₀ (mul_ne_zero two_ne_zero hKr.ne')]
  let R (n : ℕ) : ℝ := (n+1 : ℝ)*e
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  choose f hf₀ hf using flowOnIntervals hq hK hbound he heK v
  have hd (n : ℕ) (t : ℝ) (ht : t ∈ Ioo (-R n) (R n)) :
      HasDerivAt (f n) (field q t (f n t)) t :=
    (hf n t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hcover (t : ℝ) : ∃ n : ℕ, t ∈ Ioo (-R n) (R n) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (|t| / e)
    have htn := (div_lt_iff₀ he).mp hn
    refine ⟨n, abs_lt.mp (htn.trans ?_)⟩
    dsimp [R]
    exact mul_lt_mul_of_pos_right (by linarith) he
  choose idx hidx using hcover
  have hagree (n m : ℕ) (t : ℝ)
      (hn : t ∈ Ioo (-R n) (R n)) (hm : t ∈ Ioo (-R m) (R m)) :
      f n t = f m t := by
    let b := min (R n) (R m)
    have hb : 0 < b := lt_min (hR n) (hR m)
    have hsub (x : ℝ) (hx : x ∈ Ioo (-b) b) (j : ℕ) (hj : b ≤ R j) :
        x ∈ Ioo (-R j) (R j) := ⟨(neg_le_neg hj).trans_lt hx.1, hx.2.trans_le hj⟩
    have hunique := ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
      (fun t _ => (field_lipschitz hK hbound t).lipschitzOnWith)
      (show 0 ∈ Ioo (-b) b from ⟨by linarith, hb⟩)
      (fun x hx => ⟨hd n x (hsub x hx n (min_le_left _ _)), trivial⟩)
      (fun x hx => ⟨hd m x (hsub x hx m (min_le_right _ _)), trivial⟩)
      ((hf₀ n).trans (hf₀ m).symm)
    exact hunique (x := t) (abs_lt.mp (lt_min (abs_lt.mpr hn) (abs_lt.mpr hm)))
  let g := fun t => f (idx t) t
  refine ⟨g, hf₀ _, ?_⟩
  intro t
  have hloc : g =ᶠ[𝓝 t] f (idx t) := by
    filter_upwards [Ioo_mem_nhds (hidx t).1 (hidx t).2] with x hx
    exact hagree _ _ x (hidx x) hx
  rw [hloc.eq_of_nhds]
  exact (hd _ _ (hidx t)).congr_of_eventuallyEq hloc

/-- A continuous bounded coefficient has globally defined normalized real fundamental solutions. -/
theorem exists_normalized_pair_of_bounded {q : ℝ → ℝ} (hq : Continuous q)
    (hbound : ∃ B : ℝ, ∀ t, ‖q t‖ ≤ B) :
    ∃ s : BasisPair q, s.state 0 = 1 := by
  obtain ⟨B, hB⟩ := hbound
  let K : ℝ≥0 := ⟨max 1 B, zero_le_one.trans (le_max_left _ _)⟩
  have hK : 1 ≤ K := by
    change (1 : ℝ) ≤ max 1 B
    exact le_max_left _ _
  have hbound' (t : ℝ) : ‖q t‖ ≤ K := (hB t).trans (le_max_right _ _)
  obtain ⟨f, hf₀, hf⟩ := globalFlow hq hK hbound' (1, 0)
  obtain ⟨g, hg₀, hg⟩ := globalFlow hq hK hbound' (0, 1)
  let s : BasisPair q :=
    { u := fun t => (f t).1
      v := fun t => (g t).1
      du := fun t => (f t).2
      dv := fun t => (g t).2
      hu := fun t => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hf t)
      hv := fun t => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hg t)
      hdu := fun t => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hf t)
      hdv := fun t => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hg t) }
  refine ⟨s, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [s, Maxwell.Grating.SolutionPair.state, hf₀, hg₀]

/-- A continuous periodic coefficient has a normalized real fundamental pair. -/
theorem exists_normalized_pair {q : ℝ → ℝ} (hq : Continuous q) {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic q T) : ∃ s : BasisPair q, s.state 0 = 1 := by
  apply exists_normalized_pair_of_bounded hq
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image
    hq.norm.continuousOn
  refine ⟨B, fun t => ?_⟩
  have hmod := toIcoMod_mem_Ico' hT t
  have hval : q t = q (toIcoMod hT 0 t) := by
    conv_lhs => rw [← toIcoMod_add_toIcoDiv_zsmul hT 0 t]
    exact hp.zsmul _ _
  rw [hval]
  exact hB ⟨_, Ico_subset_Icc_self hmod, rfl⟩

/-- Every normalized fundamental pair produces the same transfer matrix. -/
theorem normalized_state_eq {q : ℝ → ℝ} (s s' : BasisPair q)
    (hs : s.state 0 = 1) (hs' : s'.state 0 = 1) (x : ℝ) :
    s.state x = s'.state x := by
  have h : complexify (s.state x) = complexify (s'.state x) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro w
    simpa [fromData_state, hs] using state_eq_transfer s' hs' (fromData s w) x
  ext i j
  have he := congrArg (fun A : CMat => A i j) h
  change ((s.state x i j : ℝ) : ℂ) = ((s'.state x i j : ℝ) : ℂ) at he
  exact_mod_cast he

/-- The discriminant computed by propagation of normalized Cauchy data over one period. -/
def discriminant {q : ℝ → ℝ} (hq : Continuous q) {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic q T) : ℝ :=
  ((exists_normalized_pair hq hT hp).choose.state T).trace

theorem discriminant_eq_trace {q : ℝ → ℝ} (hq : Continuous q) {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic q T) (s : BasisPair q) (hs : s.state 0 = 1) :
    discriminant hq hT hp = (s.state T).trace :=
  congrArg Matrix.trace (normalized_state_eq _ s
    (exists_normalized_pair hq hT hp).choose_spec hs T)

/-- The discriminant of a continuous periodic coefficient characterizes global Bloch solutions. -/
theorem discriminant_of_continuous_iff_bloch_solution {q : ℝ → ℝ}
    (hq : Continuous q) {T : ℝ} (hT : 0 < T) (hp : Function.Periodic q T) :
    |discriminant hq hT hp| ≤ 2 ↔ ∃ (z : ℂ) (y : Solution q),
      ‖z‖ = 1 ∧ y.state 0 ≠ 0 ∧ ∀ x, y.state (x+T) = z • y.state x :=
  discriminant_iff_bloch_solution _ (exists_normalized_pair hq hT hp).choose_spec T hp

/-- The discriminant characterizes global Bloch solutions at each prescribed phase. -/
theorem fixed_phase_of_continuous_criterion {q : ℝ → ℝ}
    (hq : Continuous q) {T : ℝ} (hT : 0 < T) (hp : Function.Periodic q T) (θ : ℝ) :
    discriminant hq hT hp = 2 * Real.cos θ ↔ ∃ y : Solution q,
      y.state 0 ≠ 0 ∧ ∀ x, y.state (x+T) =
        Complex.exp ((θ : ℂ)*Complex.I) • y.state x :=
  fixed_phase_criterion _ (exists_normalized_pair hq hT hp).choose_spec T hp θ

end Maxwell.Hill
