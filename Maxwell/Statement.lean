import Maxwell.HighEnergy
import Maxwell.Continuity

/-! # The target statement

The spectrum used here is the failure of a bounded inverse for the weak
whole-space curl--curl graph on complex solenoidal L² fields.
-/
noncomputable section
namespace Maxwell
open Set
open scoped BoundedContinuousFunction ContDiff

/-- Coordinatewise translation by an integer lattice vector. -/
def latticeTranslate (n : Fin 3 → ℤ) (x : Space) : Space := fun i => x i + n i

/-- One scalar relative permittivity, independent of the energy and of the Bloch parameter. -/
def IsDielectric (ε : Space →ᵇ ℝ) (α : ℝ) : Prop :=
  InvariantUnder latticeTranslate ε ∧ (∀ x, 0 < ε x) ∧
    dist ε (BoundedContinuousFunction.const Space 1) < α

/-- Positivity on a compact fundamental cube bounds the scalar material
away from zero throughout space. -/
theorem periodic_uniform_lower_bound (ε : Space →ᵇ ℝ)
    (hp : InvariantUnder latticeTranslate ε) (hpos : ∀ x, 0 < ε x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ ε x := by
  let Q := Icc (0 : Space) 1
  have hQ : Q.Nonempty := ⟨0, le_rfl, fun _ => zero_le_one⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hQ ε.continuous.continuousOn
  refine ⟨ε a, hpos a, fun x => ?_⟩
  let y : Space := fun i => Int.fract (x i)
  have hy : y ∈ Q := ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
  have heq : latticeTranslate (fun i => ⌊x i⌋) y = x :=
    funext fun i => Int.fract_add_floor (x i)
  have h := hp (fun i => ⌊x i⌋) y
  rw [heq] at h
  exact (hmin hy).trans_eq h.symm

/-- The finite-stage coefficients are smooth, positive, periodic, and
identically one on some open collar of every integer coordinate plane. -/
def SmoothCollarDielectric (b : Space →ᵇ ℝ) : Prop :=
  InvariantUnder latticeTranslate b ∧ (∀ x, 0 < b x) ∧
    ContDiff ℝ ∞ (b : Space → ℝ) ∧ ∃ r : ℝ, 0 < r ∧
      ∀ (x : Space) (i : Fin 3) (n : ℤ), |x i - (n : ℝ)| < r → b x = 1

theorem vacuum_smoothCollarDielectric :
    SmoothCollarDielectric (BoundedContinuousFunction.const Space 1) := by
  exact ⟨fun _ _ => rfl, fun _ => zero_lt_one, contDiff_const,
    1, zero_lt_one, fun _ _ _ _ => rfl⟩

/-- Positive-width closed resolvent intervals at arbitrarily high energies,
in pairwise infinitely many connected components. -/
def HasEscapingMaxwellGaps (ε : Space → ℝ) : Prop :=
  ∃ lo hi : ℕ → ℝ, (∀ n, 0 < lo n ∧ lo n < hi n) ∧
    (∀ R : ℝ, ∃ n, R < lo n) ∧
    (∀ n, Icc (lo n) (hi n) ⊆ (RealSpectrum ε)ᶜ) ∧
    (range (fun n ↦ connectedComponentIn (RealSpectrum ε)ᶜ (lo n))).Infinite

/-- Formal target for the manuscript's stronger counterexample theorem, at μ = 1. -/
def ContinuousDielectricCounterexample : Prop :=
  ∀ α : ℝ, 0 < α → ∃ ε : Space →ᵇ ℝ, IsDielectric ε α ∧ HasEscapingMaxwellGaps ε

/-- The stated gaps negate the half-line conclusion of the conjecture. -/
theorem HasEscapingMaxwellGaps.no_halfLine {ε : Space → ℝ} (h : HasEscapingMaxwellGaps ε) :
    ∀ R : ℝ, ¬ Ici R ⊆ RealSpectrum ε := by
  obtain ⟨lo, hi, widths, escape, gaps, _⟩ := h
  exact no_halfLine_of_escaping_gaps _ lo hi (fun n => (widths n).2) escape gaps

/-- Once the finite insertion theorem is proved for the actual Maxwell
operator, the same material works simultaneously for all the output gaps.
Unboundedness of the spectrum distinguishes their components. -/
theorem continuousDielectricCounterexample_of_gapOpeningStep
    (step : GapOpeningStep latticeTranslate RealSpectrum SmoothCollarDielectric) :
    ContinuousDielectricCounterexample := by
  intro α hα
  obtain ⟨f, hp, hpos, hd, lo, hi, habove, hw, _, hg, _, hc⟩ :=
    exists_dielectric_of_gap_step latticeTranslate RealSpectrum SmoothCollarDielectric
      vacuum_smoothCollarDielectric (fun _ h => h.1) step α hα
  obtain ⟨m, hm, hf⟩ := periodic_uniform_lower_bound f hp hpos
  refine ⟨f, ⟨hp, hpos, hd⟩, lo, hi, fun n => ⟨(Nat.cast_nonneg n).trans_lt (habove n), hw n⟩,
    ?_, hg, hc (realSpectrum_unbounded f hm hf)⟩
  intro R
  obtain ⟨n, hn⟩ := exists_nat_gt R
  exact ⟨n, hn.trans (habove n)⟩

/-- The remaining finite-stage claim of the manuscript, in physical energy
on the whole space. Each stage only asks for one interval for the new
smooth medium. Stability and infinite iteration are derived separately. -/
def FiniteGapInsertion : Prop :=
  ∀ b : Space →ᵇ ℝ, SmoothCollarDielectric b → ∀ t : ℝ, 0 < t → ∀ R : ℝ,
    ∃ (b' : Space →ᵇ ℝ) (lo hi : ℝ), SmoothCollarDielectric b' ∧
      dist b b' ≤ t ∧ R < lo ∧ lo < hi ∧ Icc lo hi ⊆ (RealSpectrum b')ᶜ

/-- Uniform positivity, stability of the full spectral graph, spectral
unboundedness and retention all follow for the physical operator. -/
theorem continuousDielectricCounterexample_of_finiteGapInsertion
    (insert : FiniteGapInsertion) : ContinuousDielectricCounterexample := by
  apply continuousDielectricCounterexample_of_gapOpeningStep
  apply gapOpeningStep_of_closed_spectrum_graph
    latticeTranslate RealSpectrum SmoothCollarDielectric (fun _ h => ⟨h.1, h.2.1⟩) _ insert
  exact isClosed_spectrum_graph_of_uniform_ellipticity latticeTranslate (fun a =>
    periodic_uniform_lower_bound a.val a.property.1 a.property.2)

end Maxwell
