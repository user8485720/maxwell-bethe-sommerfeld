import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform convergence and gap retention in the final induction.
The analytic input consists of the finite-stage approximants, their increment
bounds, and stability radii for their excluded intervals. The spectrum is a
parameter so these conclusions apply to the specified whole-space operator.
-/

namespace Maxwell

open Filter Set Topology
open scoped BoundedContinuousFunction

/-- Invariance under each member of a specified family of translations. -/
def InvariantUnder {X G : Type*} (shift : G → X → X) (f : X → ℝ) : Prop :=
  ∀ g x, f (shift g x) = f x

/-- A sup-norm Cauchy estimate gives a uniform limit and a bound by each
remaining series tail. No assumptions on the translations are required. -/
theorem limit_of_summable_increments {X G : Type*} [TopologicalSpace X]
    {shift : G → X → X} (b : ℕ → X →ᵇ ℝ) (d : ℕ → ℝ)
    (step : ∀ n, dist (b n) (b (n + 1)) ≤ d n) (hsum : Summable d)
    (period : ∀ n, InvariantUnder shift (b n)) :
    ∃ f : X →ᵇ ℝ, TendstoUniformly (fun n x ↦ b n x) f atTop ∧
      InvariantUnder shift f ∧ ∀ n, dist (b n) f ≤ ∑' k, d (n + k) := by
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d step hsum)
  have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hf
  refine ⟨f, hu, ?_, dist_le_tsum_of_dist_le_of_tendsto d step hsum hf⟩
  intro g x
  exact tendsto_nhds_unique_of_eventuallyEq (hu.tendsto_at (shift g x))
    (hu.tendsto_at x) (Eventually.of_forall fun n ↦ period n g x)

/-- The left endpoints of retained intervals witness a hole in every half-line. -/
theorem no_halfLine_of_escaping_gaps (S : Set ℝ) (lo hi : ℕ → ℝ)
    (width : ∀ n, lo n < hi n) (escape : ∀ R : ℝ, ∃ n, R < lo n)
    (gaps : ∀ n, Icc (lo n) (hi n) ⊆ Sᶜ) :
    ∀ R : ℝ, ¬ Ici R ⊆ S := by
  intro R hR
  obtain ⟨n, hn⟩ := escape R
  exact (gaps n ⟨le_rfl, (width n).le⟩) (hR hn.le)

/-- Unbounded spectral points separate infinitely many of the actual connected
components of the resolvent containing the retained intervals. -/
theorem infinitely_many_gap_components (S : Set ℝ) (lo hi : ℕ → ℝ)
    (width : ∀ n, lo n < hi n) (escape : ∀ R : ℝ, ∃ n, R < lo n)
    (gaps : ∀ n, Icc (lo n) (hi n) ⊆ Sᶜ) (unbounded : ¬ BddAbove S) :
    (range (fun n ↦ connectedComponentIn Sᶜ (lo n))).Infinite := by
  let C := fun n ↦ connectedComponentIn Sᶜ (lo n)
  have hbase (n : ℕ) : lo n ∈ C n :=
    mem_connectedComponentIn (gaps n ⟨le_rfl, (width n).le⟩)
  have bounded (n : ℕ) : BddAbove (C n) := by
    obtain ⟨s, hs, hls⟩ := not_bddAbove_iff.mp unbounded (lo n)
    refine ⟨s, fun y hy ↦ le_of_not_gt fun hsy ↦ ?_⟩
    have hmem : s ∈ C n := isPreconnected_connectedComponentIn.Icc_subset
      (hbase n) hy ⟨hls.le, hsy.le⟩
    exact (connectedComponentIn_subset Sᶜ (lo n) hmem) hs
  intro finite
  have hUnion : BddAbove (⋃ c ∈ range C, c) :=
    finite.bddAbove_biUnion.mpr (fun c ⟨n, hn⟩ ↦ hn ▸ bounded n)
  obtain ⟨R, hR⟩ := hUnion
  obtain ⟨n, hn⟩ := escape R
  exact (not_le_of_gt hn) (hR (mem_iUnion₂.mpr ⟨C n, mem_range_self n, hbase n⟩))

/-- At step zero the allowance is the smaller of positivity and contrast.
Each subsequent step also takes account of the latest stability radius. -/
noncomputable def runningAllowance (α : ℝ) (τ : ℕ → ℝ) : ℕ → ℝ
  | 0 => min 1 α
  | n + 1 => min (runningAllowance α τ n) (τ n)

/-- Step `n` goes from coefficient `n` to coefficient `n+1`. -/
noncomputable def dyadicBudget (α : ℝ) (τ : ℕ → ℝ) (n : ℕ) : ℝ :=
  runningAllowance α τ n / 2 / 2 / 2 ^ n

/-- The manuscript's adaptive budget is positive, summable, strictly within
the contrast allowance, and has every tail below the corresponding radius. -/
theorem dyadicBudget_estimates {α : ℝ} (hα : 0 < α) (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) :
    (∀ n, 0 < dyadicBudget α τ n) ∧ Summable (dyadicBudget α τ) ∧
    (∑' k, dyadicBudget α τ k) < min 1 α ∧
    ∀ n, (∑' k, dyadicBudget α τ ((n + 1) + k)) < τ n := by
  have ha (n : ℕ) : 0 < runningAllowance α τ n := by
    induction n with
    | zero => exact lt_min zero_lt_one hα
    | succ n ih => exact lt_min ih (hτ n)
  have anti : Antitone (runningAllowance α τ) :=
    antitone_nat_of_succ_le fun n ↦ min_le_left _ _
  have pos (n : ℕ) : 0 < dyadicBudget α τ n := by
    unfold dyadicBudget
    positivity [ha n]
  have dom (n k : ℕ) :
      dyadicBudget α τ (n + k) ≤ (runningAllowance α τ n / 2) / 2 / 2 ^ k := by
    unfold dyadicBudget
    have hle := anti (Nat.le_add_right n k)
    have hpow : (2 : ℝ) ^ k ≤ 2 ^ (n + k) := by
      rw [pow_add]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    exact div_le_div₀ (by positivity [ha n]) (by linarith) (by positivity) hpow
  have shifted (n : ℕ) : Summable (fun k ↦ dyadicBudget α τ (n + k)) :=
    Summable.of_nonneg_of_le (fun k ↦ (pos (n + k)).le) (dom n)
      (summable_geometric_two' _)
  have tail (n : ℕ) : (∑' k, dyadicBudget α τ (n + k)) ≤ runningAllowance α τ n / 2 :=
    ((shifted n).tsum_le_tsum (dom n) (summable_geometric_two' _)).trans_eq
      (tsum_geometric_two' _)
  refine ⟨pos, by simpa using shifted 0, ?_, ?_⟩
  · have hzero := (tail 0).trans_lt (half_lt_self (ha 0))
    simpa [runningAllowance] using hzero
  · intro n
    exact ((tail (n + 1)).trans_lt (half_lt_self (ha (n + 1)))).trans_le (min_le_right _ _)

/-- The uniform limit of the induction preserves the strict contrast and every
compact excluded interval. The first interval belongs to stage 1; stage 0 is
the constant material. The stability premise is required only on positive
periodic bounded continuous materials. -/
theorem dielectric_limit {X G : Type*} [TopologicalSpace X]
    (shift : G → X → X) (spectrum : (X → ℝ) → Set ℝ)
    (b : ℕ → X →ᵇ ℝ) (d τ lo hi : ℕ → ℝ) (α : ℝ)
    (initial : b 0 = BoundedContinuousFunction.const X 1)
    (period : ∀ n, InvariantUnder shift (b n))
    (step : ∀ n, dist (b n) (b (n + 1)) ≤ d n) (hsum : Summable d)
    (budget : (∑' k, d k) < min 1 α)
    (retention : ∀ n, (∑' k, d ((n + 1) + k)) < τ n)
    (width : ∀ n, lo n < hi n) (escape : ∀ R : ℝ, ∃ n, R < lo n)
    (stability : ∀ (n : ℕ) (g : X →ᵇ ℝ), InvariantUnder shift g →
      (∀ x, 0 < g x) → dist (b (n + 1)) g < τ n →
      Icc (lo n) (hi n) ⊆ (spectrum g)ᶜ) :
    ∃ f : X →ᵇ ℝ, TendstoUniformly (fun n x ↦ b n x) f atTop ∧
      InvariantUnder shift f ∧ (∀ x, 0 < f x) ∧
      dist f (BoundedContinuousFunction.const X 1) < α ∧
      (∀ n, Icc (lo n) (hi n) ⊆ (spectrum f)ᶜ) ∧
      (∀ R : ℝ, ¬ Ici R ⊆ spectrum f) ∧
      (¬ BddAbove (spectrum f) →
        (range (fun n ↦ connectedComponentIn (spectrum f)ᶜ (lo n))).Infinite) := by
  obtain ⟨f, hu, hp, htail⟩ := limit_of_summable_increments b d step hsum period
  have hone : dist f (BoundedContinuousFunction.const X 1) < min 1 α := by
    rw [← initial, dist_comm]
    exact (by simpa using htail 0 : dist (b 0) f ≤ ∑' k, d k) |>.trans_lt budget
  have hpos (x : X) : 0 < f x := by
    have hx := (BoundedContinuousFunction.dist_coe_le_dist (f := f)
      (g := BoundedContinuousFunction.const X 1) x).trans_lt (hone.trans_le (min_le_left _ _))
    change dist (f x) (1 : ℝ) < 1 at hx
    rw [Real.dist_eq, abs_lt] at hx
    linarith [hx.1]
  have hg (n : ℕ) := stability n f hp hpos ((htail (n + 1)).trans_lt (retention n))
  exact ⟨f, hu, hp, hpos, hone.trans_le (min_le_right _ _), hg,
    no_halfLine_of_escaping_gaps _ _ _ width escape hg,
    infinitely_many_gap_components _ _ _ width escape hg⟩


/-- Finite-stage analytic input. The class `P` carries the smoothness and
collar conditions needed to repeat the insertion. The radius refers to a
closed gap with positive width for all nearby positive periodic coefficients. -/
def GapOpeningStep {X G : Type*} [TopologicalSpace X]
    (shift : G → X → X) (spectrum : (X → ℝ) → Set ℝ) (P : (X →ᵇ ℝ) → Prop) : Prop :=
  ∀ (b : X →ᵇ ℝ), P b → ∀ t : ℝ, 0 < t → ∀ R : ℝ,
    ∃ (b' : X →ᵇ ℝ) (lo hi τ : ℝ), P b' ∧ dist b b' ≤ t ∧ R < lo ∧
      lo < hi ∧ 0 < τ ∧ ∀ g : X →ᵇ ℝ, InvariantUnder shift g →
        (∀ x, 0 < g x) → dist b' g < τ → Icc lo hi ⊆ (spectrum g)ᶜ


/-- Joint closure of spectral membership in coefficient and energy gives one
tolerance for an entire compact excluded set. The parameter space may itself
be a subtype of admissible materials. -/
theorem gap_radius_of_closed_spectrum_graph {A : Type*} [PseudoMetricSpace A]
    (S : A → Set ℝ) (closedGraph : IsClosed {p : A × ℝ | p.2 ∈ S p.1})
    (a : A) (K : Set ℝ) (hK : IsCompact K) (gap : K ⊆ (S a)ᶜ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ a' : A, dist a a' < τ → K ⊆ (S a')ᶜ := by
  have excl : ({a} : Set A) ×ˢ K ⊆ {p : A × ℝ | p.2 ∈ S p.1}ᶜ := by
    rintro ⟨a', z⟩ ⟨ha', hz⟩
    have h : a' = a := mem_singleton_iff.mp ha'
    subst a'
    exact gap hz
  obtain ⟨U, V, hU, _, ha, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK closedGraph.isOpen_compl excl
  obtain ⟨τ, hτ, hball⟩ := Metric.isOpen_iff.mp hU a (ha (mem_singleton _))
  refine ⟨τ, hτ, fun a' hd z hz ↦ ?_⟩
  exact hUV (show (a', z) ∈ U ×ˢ V from ⟨hball (Metric.mem_ball'.mpr hd), hV hz⟩)

/-- The sup-metric subspace on which gap stability is used by the induction. -/
abbrev PositivePeriodicCoefficient {X G : Type*} [TopologicalSpace X]
    (shift : G → X → X) :=
  {b : X →ᵇ ℝ // InvariantUnder shift b ∧ ∀ x, 0 < b x}

/-- It suffices to construct an excluded interval for the new stage and to
establish joint closure of spectral membership on admissible materials. -/
theorem gapOpeningStep_of_closed_spectrum_graph {X G : Type*} [TopologicalSpace X]
    (shift : G → X → X) (spectrum : (X → ℝ) → Set ℝ) (P : (X →ᵇ ℝ) → Prop)
    (admissible : ∀ b, P b → InvariantUnder shift b ∧ ∀ x, 0 < b x)
    (closedGraph : IsClosed {p : PositivePeriodicCoefficient shift × ℝ |
      p.2 ∈ spectrum p.1.val})
    (insert : ∀ b, P b → ∀ t : ℝ, 0 < t → ∀ R : ℝ,
      ∃ (b' : X →ᵇ ℝ) (lo hi : ℝ), P b' ∧ dist b b' ≤ t ∧ R < lo ∧
        lo < hi ∧ Icc lo hi ⊆ (spectrum b')ᶜ) :
    GapOpeningStep shift spectrum P := by
  intro b hb t ht R
  obtain ⟨b', lo, hi, hb', hdist, hleft, hwidth, hgap⟩ := insert b hb t ht R
  let a : PositivePeriodicCoefficient shift := ⟨b', admissible b' hb'⟩
  obtain ⟨τ, hτ, hstable⟩ := gap_radius_of_closed_spectrum_graph
    (fun g : PositivePeriodicCoefficient shift ↦ spectrum g.val) closedGraph a (Icc lo hi)
    isCompact_Icc hgap
  exact ⟨b', lo, hi, τ, hb', hdist, hleft, hwidth, hτ, fun g hp hpos hd ↦
    hstable ⟨g, hp, hpos⟩ hd⟩

/-- The coefficient and numerical data carried from one insertion to the next. -/
private structure Approximation (X : Type*) [TopologicalSpace X] where
  coeff : X →ᵇ ℝ
  left : ℝ
  right : ℝ
  radius : ℝ
  allowance : ℝ

/-- A repeatable finite-stage gap-opening theorem implies the desired single
limit material. All tolerance choices and the sequence of approximants are
constructed internally. If the spectrum is unbounded, the retained intervals
belong to infinitely many distinct resolvent components. -/
theorem exists_dielectric_of_gap_step {X G : Type*} [TopologicalSpace X]
    (shift : G → X → X) (spectrum : (X → ℝ) → Set ℝ) (P : (X →ᵇ ℝ) → Prop)
    (init : P (BoundedContinuousFunction.const X 1))
    (period : ∀ b, P b → InvariantUnder shift b)
    (extend : GapOpeningStep shift spectrum P) (α : ℝ) (hα : 0 < α) :
    ∃ f : X →ᵇ ℝ, InvariantUnder shift f ∧ (∀ x, 0 < f x) ∧
      dist f (BoundedContinuousFunction.const X 1) < α ∧
      ∃ lo hi : ℕ → ℝ, (∀ n : ℕ, (n : ℝ) < lo n) ∧ (∀ n, lo n < hi n) ∧
        (∀ n, hi n < lo (n + 1)) ∧ (∀ n, Icc (lo n) (hi n) ⊆ (spectrum f)ᶜ) ∧
        (∀ R : ℝ, ¬ Ici R ⊆ spectrum f) ∧
        (¬ BddAbove (spectrum f) →
          (range (fun n ↦ connectedComponentIn (spectrum f)ᶜ (lo n))).Infinite) := by
  classical
  let State := {s : Approximation X // P s.coeff ∧ 0 < s.allowance}
  let first : State :=
    ⟨⟨BoundedContinuousFunction.const X 1, 0, 0, 1, min 1 α⟩, init, lt_min zero_lt_one hα⟩
  let Next (n : ℕ) (s u : State) : Prop :=
    dist s.val.coeff u.val.coeff ≤ s.val.allowance / 2 / 2 / 2 ^ n ∧
    max (n : ℝ) s.val.right < u.val.left ∧ u.val.left < u.val.right ∧
    0 < u.val.radius ∧ u.val.allowance = min s.val.allowance u.val.radius ∧
    ∀ g : X →ᵇ ℝ, InvariantUnder shift g → (∀ x, 0 < g x) →
      dist u.val.coeff g < u.val.radius → Icc u.val.left u.val.right ⊆ (spectrum g)ᶜ
  have advance (n : ℕ) (s : State) : ∃ u : State, Next n s u := by
    have ht : 0 < s.val.allowance / 2 / 2 / 2 ^ n := by positivity [s.property.2]
    obtain ⟨c, l, r, τ, hc, hd, hleft, hright, hτ, hstable⟩ :=
      extend s.val.coeff s.property.1 _ ht (max (n : ℝ) s.val.right)
    exact ⟨⟨⟨c, l, r, τ, min s.val.allowance τ⟩, hc, lt_min s.property.2 hτ⟩,
      hd, hleft, hright, hτ, rfl, hstable⟩
  choose next hnext using advance
  let s (n : ℕ) : State := Nat.rec first (fun k v ↦ next k v) n
  have hstep (n : ℕ) : Next n (s n) (s (n + 1)) := hnext n (s n)
  let b (n : ℕ) := (s n).val.coeff
  let τ (n : ℕ) := (s (n+1)).val.radius
  let lo (n : ℕ) := (s (n+1)).val.left
  let hi (n : ℕ) := (s (n+1)).val.right
  have allowance (n : ℕ) : (s n).val.allowance = runningAllowance α τ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact ((hstep n).2.2.2.2.1).trans (congrArg (min · (τ n)) ih)
  obtain ⟨_, hsum, budget, retention⟩ :=
    dyadicBudget_estimates hα τ (fun n ↦ (hstep n).2.2.2.1)
  have increments (n : ℕ) : dist (b n) (b (n + 1)) ≤ dyadicBudget α τ n := by
    simpa only [b, dyadicBudget, ← allowance n] using (hstep n).1
  have above (n : ℕ) : (n : ℝ) < lo n := (le_max_left _ _).trans_lt (hstep n).2.1
  have width (n : ℕ) : lo n < hi n := (hstep n).2.2.1
  have ordered (n : ℕ) : hi n < lo (n + 1) :=
    (le_max_right _ _).trans_lt (hstep (n + 1)).2.1
  have escape (R : ℝ) : ∃ n, R < lo n := by
    obtain ⟨n, hn⟩ := exists_nat_gt R
    exact ⟨n, hn.trans (above n)⟩
  obtain ⟨f, _, hper, hpos, hdist, hgaps, hno, hinf⟩ :=
    dielectric_limit shift spectrum b (dyadicBudget α τ) τ lo hi α rfl
      (fun n ↦ period _ (s n).property.1) increments hsum budget retention width escape
      (fun n ↦ (hstep n).2.2.2.2.2)
  exact ⟨f, hper, hpos, hdist, lo, hi, above, width, ordered, hgaps, hno, hinf⟩

end Maxwell
