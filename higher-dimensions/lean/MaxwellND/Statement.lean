import Maxwell.Limit
import MaxwellND.Operator

/-! The higher-dimensional assertion uses the actual distributional operator.
The terminal reduction states its three analytic hypotheses explicitly. -/

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
namespace MaxwellND

open Set
open scoped BoundedContinuousFunction ContDiff

def latticeTranslate {n : ℕ} (j : Fin n → ℤ) (x : Space n) : Space n := fun i => x i + j i

def IsDielectric {n : ℕ} (ε : Space n →ᵇ ℝ) (α : ℝ) : Prop :=
  Maxwell.InvariantUnder latticeTranslate ε ∧ (∀ x, 0 < ε x) ∧
  dist ε (BoundedContinuousFunction.const (Space n) 1) < α

def SmoothCollar {n : ℕ} (ε : Space n →ᵇ ℝ) : Prop :=
  Maxwell.InvariantUnder latticeTranslate ε ∧ (∀ x, 0 < ε x) ∧
  ContDiff ℝ ∞ (ε : Space n → ℝ) ∧ ∃ r : ℝ, 0 < r ∧
    ∀ (x : Space n) (i : Fin n) (j : ℤ), |x i - (j : ℝ)| < r → ε x = 1

/-- Genuine bounded positive components of the real resolvent. The left endpoints
escape in order, and the family of components is infinite. -/
def EscapingBoundedGaps (S : Set ℝ) : Prop :=
  ∃ lo hi : ℕ → ℝ, (∀ j : ℕ, (j : ℝ) < lo j ∧ lo j < hi j ∧ hi j < lo (j+1)) ∧
    (∀ j, Icc (lo j) (hi j) ⊆ Sᶜ) ∧
    (∀ j, let C := connectedComponentIn Sᶜ (lo j)
          BddBelow C ∧ BddAbove C ∧ C ⊆ Ioi 0) ∧
    (range (fun j => connectedComponentIn Sᶜ (lo j))).Infinite

def ContinuousDielectricCounterexample (n : ℕ) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ ε : Space n →ᵇ ℝ, IsDielectric ε α ∧ EscapingBoundedGaps (RealSpectrum ε)

/-- Theorem 6.1 of the manuscript, recorded as an explicit target. -/
def AllDimensionsCounterexample : Prop :=
  ∀ n : ℕ, 3 ≤ n → ContinuousDielectricCounterexample n

theorem EscapingBoundedGaps.no_halfLine {S : Set ℝ} (h : EscapingBoundedGaps S) (R : ℝ) :
    ¬ Ici R ⊆ S := by
  obtain ⟨lo, hi, horder, hgaps, _, _⟩ := h
  obtain ⟨j, hj⟩ := exists_nat_gt R
  exact fun hr => hgaps j ⟨le_rfl, (horder j).2.1.le⟩ (hr (hj.trans (horder j).1).le)

/-- With a counterexample in hand, the literal high-energy half-line claim fails
even among dielectric functions with any prescribed positive uniform contrast. -/
theorem not_halfLine_of_counterexample {n : ℕ} (h : ContinuousDielectricCounterexample n)
    (α : ℝ) (hα : 0 < α) :
    ¬ ∀ ε : Space n →ᵇ ℝ, IsDielectric ε α → ∃ R : ℝ, Ici R ⊆ RealSpectrum ε := by
  obtain ⟨ε, ha, hg⟩ := h α hα
  intro hfull
  obtain ⟨R, hR⟩ := hfull ε ha
  exact hg.no_halfLine R hR

/-- After skipping the intervals below one positive spectral point, all the
components containing the remaining intervals are bounded on both sides. -/
theorem escapingBoundedGaps_of_intervals {S : Set ℝ} {lo hi : ℕ → ℝ}
    (habove : ∀ j : ℕ, (j : ℝ) < lo j) (hwidth : ∀ j, lo j < hi j)
    (hnext : ∀ j, hi j < lo (j+1)) (hgaps : ∀ j, Icc (lo j) (hi j) ⊆ Sᶜ)
    (hunbounded : ¬ BddAbove S) : EscapingBoundedGaps S := by
  obtain ⟨s, hs, hspos⟩ := not_bddAbove_iff.mp hunbounded 0
  obtain ⟨N, hN⟩ := exists_nat_gt s
  let l := fun j : ℕ => lo (N+j)
  let r := fun j : ℕ => hi (N+j)
  have hlo (j : ℕ) : (j : ℝ) < l j := by
    exact (Nat.cast_le.mpr (Nat.le_add_left j N)).trans_lt (habove _)
  have hsl (j : ℕ) : s < l j :=
    (hN.trans_le (Nat.cast_le.mpr (Nat.le_add_right N j))).trans (habove _)
  have hg (j : ℕ) : Icc (l j) (r j) ⊆ Sᶜ := hgaps _
  have hw (j : ℕ) : l j < r j := hwidth _
  have hesc (R : ℝ) : ∃ j, R < l j := by
    obtain ⟨j, hj⟩ := exists_nat_gt R
    exact ⟨j, hj.trans (hlo j)⟩
  refine ⟨l, r, fun j => ⟨hlo j, hw j, hnext _⟩, hg, ?_,
    Maxwell.infinitely_many_gap_components S l r hw hesc hg hunbounded⟩
  intro j
  let C := connectedComponentIn Sᶜ (l j)
  have hmem : l j ∈ C := mem_connectedComponentIn (hg j ⟨le_rfl, (hw j).le⟩)
  have lower (y : ℝ) (hy : y ∈ C) : s < y := by
    by_contra! h
    have hsC : s ∈ C := isPreconnected_connectedComponentIn.Icc_subset hy hmem ⟨h, (hsl j).le⟩
    exact connectedComponentIn_subset Sᶜ (l j) hsC hs
  obtain ⟨u, hu, hupper⟩ := not_bddAbove_iff.mp hunbounded (l j)
  refine ⟨⟨s, fun y hy => (lower y hy).le⟩, ⟨u, fun y hy => ?_⟩,
    fun y hy => hspos.trans (lower y hy)⟩
  by_contra! h
  have huC : u ∈ C := isPreconnected_connectedComponentIn.Icc_subset hmem hy ⟨hupper.le, h.le⟩
  exact connectedComponentIn_subset Sᶜ (l j) huC hu

/-- Admissible positive periodic continuous dielectrics have a uniform lower bound. -/
theorem periodic_uniform_lower_bound {n : ℕ} (ε : Space n →ᵇ ℝ)
    (hp : Maxwell.InvariantUnder latticeTranslate ε) (hpos : ∀ x, 0 < ε x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ ε x := by
  let Q := Icc (0 : Space n) 1
  have hQ : Q.Nonempty := ⟨0, le_rfl, fun _ => zero_le_one⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hQ ε.continuous.continuousOn
  refine ⟨ε a, hpos a, fun x => ?_⟩
  let y : Space n := fun i => Int.fract (x i)
  have hy : y ∈ Q := ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
  have heq : latticeTranslate (fun i => ⌊x i⌋) y = x :=
    funext fun i => Int.fract_add_floor (x i)
  exact (hmin hy).trans_eq ((hp (fun i => ⌊x i⌋) y).symm.trans (congrArg ε heq))

def FiniteGapInsertion (n : ℕ) : Prop :=
  ∀ b : Space n →ᵇ ℝ, SmoothCollar b → ∀ t : ℝ, 0 < t → ∀ R : ℝ,
    ∃ (b' : Space n →ᵇ ℝ) (lo hi : ℝ), SmoothCollar b' ∧ dist b b' ≤ t ∧
      R < lo ∧ lo < hi ∧ Icc lo hi ⊆ (RealSpectrum b')ᶜ

/-- Conditional only: each hypothesis is about the physical operator in Operator.lean.
The proof constructs one dielectric containing all retained gaps. -/
theorem counterexample_of_finite_insertion {n : ℕ} (insert : FiniteGapInsertion n)
    (stable : IsClosed {p : Maxwell.PositivePeriodicCoefficient (@latticeTranslate n) × ℝ |
      p.2 ∈ RealSpectrum p.1.val})
    (unbounded : ∀ (ε : Space n →ᵇ ℝ), (∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ ε x) →
      ¬ BddAbove (RealSpectrum ε)) : ContinuousDielectricCounterexample n := by
  intro α hα
  have vacuum : SmoothCollar (BoundedContinuousFunction.const (Space n) 1) :=
    ⟨fun _ _ => rfl, fun _ => zero_lt_one, contDiff_const, 1, zero_lt_one, fun _ _ _ _ => rfl⟩
  have step := Maxwell.gapOpeningStep_of_closed_spectrum_graph
    (@latticeTranslate n) RealSpectrum SmoothCollar (fun _ h => ⟨h.1, h.2.1⟩) stable insert
  obtain ⟨ε, hp, hpos, hdist, lo, hi, ha, hw, hn, hg, _, _⟩ :=
    Maxwell.exists_dielectric_of_gap_step (@latticeTranslate n) RealSpectrum SmoothCollar vacuum
      (fun _ h => h.1) step α hα
  exact ⟨ε, ⟨hp, hpos, hdist⟩, escapingBoundedGaps_of_intervals ha hw hn hg
    (unbounded ε (periodic_uniform_lower_bound ε hp hpos))⟩

end MaxwellND
