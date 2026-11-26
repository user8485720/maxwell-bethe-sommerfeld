import Maxwell.HillExistence
import Mathlib.Analysis.ODE.Gronwall

/-! # Continuous Hill monodromy and finite hyperbolic libraries -/

noncomputable section
namespace Maxwell.Hill

open Filter Set
open scoped NNReal Topology

private def cauchyField (q : ℝ → ℝ) (t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.2, q t * y.1)

private theorem cauchyField_lipschitz {q : ℝ → ℝ} {t : ℝ} {K : ℝ≥0}
    (hK : 1 ≤ K) (hq : ‖q t‖ ≤ K) : LipschitzWith K (cauchyField q t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  change max ‖x.2 - y.2‖ ‖q t * x.1 - q t * y.1‖ ≤
    (K : ℝ) * max ‖x.1 - y.1‖ ‖x.2 - y.2‖
  apply max_le
  · have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
    exact (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) hk)
  · rw [← mul_sub, norm_mul]
    exact mul_le_mul hq (le_max_left _ _) (norm_nonneg _) K.coe_nonneg

/-- The real Cauchy data in one column of a fundamental pair. -/
def cauchyColumn {q : ℝ → ℝ} (s : BasisPair q) (j : Fin 2) (t : ℝ) : ℝ × ℝ :=
  (s.state t 0 j, s.state t 1 j)

private theorem cauchyColumn_deriv {q : ℝ → ℝ}
    (s : BasisPair q) (j : Fin 2) (t : ℝ) :
    HasDerivAt (cauchyColumn s j) (cauchyField q t (cauchyColumn s j t)) t := by
  fin_cases j
  · exact (s.hu t).prodMk (s.hdu t)
  · exact (s.hv t).prodMk (s.hdv t)

/-- Grönwall comparison of normalized fundamental columns for two coefficients
whose difference is bounded uniformly across the propagation interval. -/
theorem cauchyColumn_dist_le_of_coefficient_bound {q r : ℝ → ℝ}
    {T M δ : ℝ} {K : ℝ≥0} (s : BasisPair q) (t : BasisPair r) (j : Fin 2)
    (hs : s.state 0 = 1) (ht : t.state 0 = 1) (hK : 1 ≤ K)
    (hr : ∀ x ∈ Icc 0 T, ‖r x‖ ≤ K) (hδ : ∀ x ∈ Icc 0 T, ‖q x - r x‖ ≤ δ)
    (hM : ∀ x ∈ Icc 0 T, ‖(cauchyColumn s j x).1‖ ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 T) :
    dist (cauchyColumn t j x) (cauchyColumn s j x) ≤ gronwallBound 0 K (δ * M) x := by
  let f := cauchyColumn s j
  let g := cauchyColumn t j
  have hlip (x : ℝ) (hx : x ∈ Ico 0 T) :
      LipschitzOnWith K (cauchyField r x) univ :=
    (cauchyField_lipschitz hK (hr x (Ico_subset_Icc_self hx))).lipschitzOnWith
  have herr (x : ℝ) (hx : x ∈ Ico 0 T) :
      dist (cauchyField q x (f x)) (cauchyField r x (f x)) ≤ δ * M := by
    rw [dist_eq_norm]
    change max ‖(f x).2 - (f x).2‖ ‖q x * (f x).1 - r x * (f x).1‖ ≤ _
    rw [sub_self, norm_zero, max_eq_right (norm_nonneg _), ← sub_mul, norm_mul]
    have hD := hδ x (Ico_subset_Icc_self hx)
    have hC := hM x (Ico_subset_Icc_self hx)
    exact mul_le_mul hD hC (norm_nonneg _) ((norm_nonneg _).trans hD)
  have hinit : dist (g 0) (f 0) ≤ 0 := by
    simp [g, f, cauchyColumn, ht, hs]
  have hb := dist_le_of_approx_trajectories_ODE_of_mem (εf := 0) hlip
    (HasDerivAt.continuousOn fun x _ => cauchyColumn_deriv t j x)
    (fun x _ => (cauchyColumn_deriv t j x).hasDerivWithinAt)
    (fun _ _ => by simp) (fun _ _ => trivial)
    (HasDerivAt.continuousOn fun x _ => cauchyColumn_deriv s j x)
    (fun x _ => (cauchyColumn_deriv s j x).hasDerivWithinAt)
    herr (fun _ _ => trivial) hinit x hx
  simpa only [zero_add, sub_zero] using hb

private def couplingCoefficient (W : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) := p.1 * W x - p.2

private theorem continuous_couplingCoefficient (W : ℝ → ℝ) (hW : Continuous W) (p : ℝ × ℝ) :
    Continuous (couplingCoefficient W p) :=
  (continuous_const.mul hW).sub continuous_const

private theorem periodic_couplingCoefficient (W : ℝ → ℝ) {T : ℝ} (hp : Function.Periodic W T)
    (p : ℝ × ℝ) : Function.Periodic (couplingCoefficient W p) T := by
  intro x
  simp only [couplingCoefficient, hp x]

private def couplingPair (W : ℝ → ℝ) (hW : Continuous W) {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic W T) (p : ℝ × ℝ) : BasisPair (couplingCoefficient W p) :=
  (exists_normalized_pair (continuous_couplingCoefficient W hW p) hT
    (periodic_couplingCoefficient W hp p)).choose

private theorem couplingPair_normalized (W : ℝ → ℝ) (hW : Continuous W) {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic W T) (p : ℝ × ℝ) : (couplingPair W hW hT hp p).state 0 = 1 :=
  (exists_normalized_pair (continuous_couplingCoefficient W hW p) hT
    (periodic_couplingCoefficient W hp p)).choose_spec

/-- The actual monodromy of `-u'' + c W u = E u`, evaluated at `p = (c,E)`. -/
def couplingMonodromy (W : ℝ → ℝ) (hW : Continuous W) {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic W T) (p : ℝ × ℝ) : Mat :=
  (couplingPair W hW hT hp p).state T

/-- The trace discriminant of `-u'' + c W u = E u` in its native period. -/
def couplingDiscriminant (W : ℝ → ℝ) (hW : Continuous W) {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic W T) (p : ℝ × ℝ) : ℝ :=
  discriminant (continuous_couplingCoefficient W hW p) hT (periodic_couplingCoefficient W hp p)

theorem couplingDiscriminant_eq_trace (W : ℝ → ℝ) (hW : Continuous W) {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic W T) (p : ℝ × ℝ) :
    couplingDiscriminant W hW hT hp p = (couplingMonodromy W hW hT hp p).trace := rfl

theorem couplingDiscriminant_eq_trace_of_basisPair (W : ℝ → ℝ) (hW : Continuous W)
    {T : ℝ} (hT : 0 < T) (hp : Function.Periodic W T) (p : ℝ × ℝ)
    (s : BasisPair (fun x => p.1 * W x - p.2)) (hs : s.state 0 = 1) :
    couplingDiscriminant W hW hT hp p = (s.state T).trace :=
  discriminant_eq_trace (continuous_couplingCoefficient W hW p) hT
    (periodic_couplingCoefficient W hp p) s hs

/-- Repeating a native profile cell `n` times raises its monodromy to the
`n`th power, independently of the periods of other profiles. -/
theorem couplingMonodromy_repeat (W : ℝ → ℝ) (hW : Continuous W) {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic W T) (n : ℕ) (hn : 0 < n) (p : ℝ × ℝ) :
    couplingMonodromy W hW (T := (n : ℝ) * T) (mul_pos (Nat.cast_pos.mpr hn) hT)
      (by simpa only [nsmul_eq_mul] using hp.nsmul n) p =
        (couplingMonodromy W hW hT hp p) ^ n := by
  have hnT : 0 < (n : ℝ) * T := mul_pos (Nat.cast_pos.mpr hn) hT
  have hnp : Function.Periodic W ((n : ℝ) * T) := by
    simpa only [nsmul_eq_mul] using hp.nsmul n
  unfold couplingMonodromy
  rw [normalized_state_eq (couplingPair W hW hnT hnp p) (couplingPair W hW hT hp p)
    (couplingPair_normalized W hW hnT hnp p) (couplingPair_normalized W hW hT hp p)]
  simpa only [zero_add, couplingPair_normalized, one_mul] using
    fundamental_nat_period (couplingPair W hW hT hp p) (couplingPair_normalized W hW hT hp p)
      T (periodic_couplingCoefficient W hp p) 0 n

/-- The joint parameter inequality follows from a uniform bound on the fixed
profile over its cell and Grönwall comparison of the two normalized columns. -/
private theorem continuous_couplingColumn (W : ℝ → ℝ) (hW : Continuous W) {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic W T) (j : Fin 2) :
    Continuous (fun p : ℝ × ℝ => cauchyColumn (couplingPair W hW hT hp p) j T) := by
  rw [continuous_iff_continuousAt]
  intro p
  let s := couplingPair W hW hT hp p
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image
    hW.norm.continuousOn
  let B := max B₀ 0
  have hB (x : ℝ) (hx : x ∈ Icc 0 T) : ‖W x‖ ≤ B :=
    (hB₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hBpos : 0 ≤ B := le_max_right _ _
  have hcont : Continuous (fun x => (cauchyColumn s j x).1) :=
    continuous_fst.comp (continuous_iff_continuousAt.mpr fun x =>
      (cauchyColumn_deriv s j x).continuousAt)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image
    hcont.norm.continuousOn
  let M := max M₀ 0
  have hM (x : ℝ) (hx : x ∈ Icc 0 T) : ‖(cauchyColumn s j x).1‖ ≤ M :=
    (hM₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  let K : ℝ≥0 := ⟨1 + ‖p.1‖ * B + ‖p.2‖, by positivity⟩
  have hK : 1 ≤ K := by
    have hk : (1 : ℝ) ≤ K := by
      change (1 : ℝ) ≤ 1 + ‖p.1‖ * B + ‖p.2‖
      linarith [mul_nonneg (norm_nonneg p.1) hBpos, norm_nonneg p.2]
    exact_mod_cast hk
  let δ (p' : ℝ × ℝ) := ‖p'.1 - p.1‖ * B + ‖p'.2 - p.2‖
  have hδcont : Continuous δ := by
    exact ((continuous_fst.sub continuous_const).norm.mul continuous_const).add
      (continuous_snd.sub continuous_const).norm
  have hδbound (p' : ℝ × ℝ) (x : ℝ) (hx : x ∈ Icc 0 T) :
      ‖couplingCoefficient W p x - couplingCoefficient W p' x‖ ≤ δ p' := by
    rw [show couplingCoefficient W p x - couplingCoefficient W p' x =
      (p.1 - p'.1) * W x - (p.2 - p'.2) by unfold couplingCoefficient; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_sub_rev p.1 p'.1, norm_sub_rev p.2 p'.2]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB x hx) (norm_nonneg _)) (le_refl _)
  have hδzero : δ p = 0 := by simp [δ]
  have hδclose := (hδcont.tendsto p).eventually_lt_const (show δ p < 1 by simp [hδzero])
  let G (p' : ℝ × ℝ) := gronwallBound 0 K (δ p' * M) T
  have hG : Continuous G :=
    (gronwallBound_continuous_ε 0 K T).comp (hδcont.mul continuous_const)
  have hGzero : G p = 0 := by simp [G, hδzero, gronwallBound_ε0_δ0]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hδclose, (hG.tendsto p).eventually_lt_const (show G p < ε by rwa [hGzero])]
    with p' hsmall hGsmall
  have hq (x : ℝ) (hx : x ∈ Icc 0 T) : ‖couplingCoefficient W p' x‖ ≤ K := by
    have hd := hδbound p' x hx
    rw [norm_sub_rev] at hd
    have hb : ‖couplingCoefficient W p x‖ ≤ ‖p.1‖ * B + ‖p.2‖ := by
      unfold couplingCoefficient
      exact (norm_sub_le _ _).trans (by
        rw [norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hB x hx) (norm_nonneg _)) (le_refl _))
    calc
      _ ≤ ‖couplingCoefficient W p' x - couplingCoefficient W p x‖ +
          ‖couplingCoefficient W p x‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (couplingCoefficient W p' x - couplingCoefficient W p x) (couplingCoefficient W p x)
      _ ≤ δ p' + (‖p.1‖ * B + ‖p.2‖) := add_le_add hd hb
      _ ≤ (K : ℝ) := by change _ ≤ 1 + ‖p.1‖ * B + ‖p.2‖; linarith
  exact (cauchyColumn_dist_le_of_coefficient_bound s (couplingPair W hW hT hp p') j
    (couplingPair_normalized W hW hT hp p) (couplingPair_normalized W hW hT hp p')
    hK hq (hδbound p') hM ⟨hT.le, le_rfl⟩).trans_lt hGsmall

/-- Joint continuity of the monodromy matrix in physical coupling and energy. -/
theorem continuous_couplingMonodromy (W : ℝ → ℝ) (hW : Continuous W) {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic W T) :
    Continuous (couplingMonodromy W hW hT hp) := by
  apply continuous_matrix
  intro i j
  fin_cases i
  · exact continuous_fst.comp (continuous_couplingColumn W hW hT hp j)
  · exact continuous_snd.comp (continuous_couplingColumn W hW hT hp j)

/-- Joint continuity of the actual Hill discriminant. -/
theorem continuous_couplingDiscriminant (W : ℝ → ℝ) (hW : Continuous W) {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic W T) :
    Continuous (couplingDiscriminant W hW hT hp) := by
  change Continuous (fun p : ℝ × ℝ => (couplingMonodromy W hW hT hp p).trace)
  simp only [Matrix.trace_fin_two]
  have h := continuous_couplingMonodromy W hW hT hp
  exact (h.matrix_elem 0 0).add (h.matrix_elem 1 1)

/-- Pointwise hyperbolicity on a compact set gives a finite library and a common
positive trace margin. The profiles retain their individual periods. -/
theorem exists_finite_hyperbolic_library {ι : Type*} (W : ι → ℝ → ℝ) (T : ι → ℝ)
    (hW : ∀ i, Continuous (W i)) (hT : ∀ i, 0 < T i)
    (hp : ∀ i, Function.Periodic (W i) (T i)) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hcover : ∀ p ∈ K, ∃ i, 2 < |couplingDiscriminant (W i) (hW i) (hT i) (hp i) p|) :
    ∃ (F : Finset ι) (η : ℝ), 0 < η ∧ ∀ p ∈ K, ∃ i ∈ F,
      2 + η ≤ |couplingDiscriminant (W i) (hW i) (hT i) (hp i) p| := by
  classical
  let tr (i : ι) := couplingDiscriminant (W i) (hW i) (hT i) (hp i)
  choose i hi using fun p : K => hcover p p.property
  let m (p : K) := (|tr (i p) p| - 2) / 2
  have hm (p : K) : 0 < m p := half_pos (sub_pos.mpr (hi p))
  let U (p : K) : Set (ℝ × ℝ) := {q | 2 + m p < |tr (i p) q|}
  have hUo (p : K) : IsOpen (U p) := by
    have ht := continuous_couplingDiscriminant (W (i p)) (hW (i p)) (hT (i p)) (hp (i p))
    exact isOpen_lt continuous_const (continuous_abs.comp ht)
  have hsub : K ⊆ ⋃ p : K, U p := by
    intro p hp'
    apply mem_iUnion.mpr
    refine ⟨⟨p, hp'⟩, ?_⟩
    change 2 + m ⟨p, hp'⟩ < |tr (i ⟨p, hp'⟩) p|
    have h := hi ⟨p, hp'⟩
    change 2 < |tr (i ⟨p, hp'⟩) p| at h
    dsimp only [m]
    linarith
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U hUo hsub
  by_cases hne : F.Nonempty
  · obtain ⟨p₀, _, hmin⟩ := F.exists_min_image m hne
    refine ⟨F.image i, m p₀, hm p₀, ?_⟩
    intro p hp'
    obtain ⟨q, hqF, hq⟩ := mem_iUnion₂.mp (hF hp')
    exact ⟨i q, Finset.mem_image.mpr ⟨q, hqF, rfl⟩,
      (add_le_add (le_refl 2) (hmin q hqF)).trans (le_of_lt hq)⟩
  · refine ⟨∅, 1, one_pos, ?_⟩
    intro p hp'
    obtain ⟨q, hqF, _⟩ := mem_iUnion₂.mp (hF hp')
    exact (hne ⟨q, hqF⟩).elim

end Maxwell.Hill
