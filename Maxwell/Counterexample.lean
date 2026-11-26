import Maxwell.CompositeFrequencyProximity
import Maxwell.CompositeInsertion

/-! # A continuous scalar dielectric with infinitely many Maxwell gaps -/

namespace Maxwell
open Set
open scoped BoundedContinuousFunction

/-- One scalar, unit-periodic dielectric, arbitrarily close to vacuum in the
uniform norm, with positive-width whole-space gaps in infinitely many
distinct components at unbounded squared frequencies. -/
theorem continuousDielectricCounterexample : ContinuousDielectricCounterexample :=
  continuousDielectricCounterexample_of_finiteGapInsertion
    (finiteGapInsertion_of_compositeSpectralProximity compositeSpectralProximity)

/-- The counterexample violates the claimed spectral half-line at every
positive tolerance from the vacuum dielectric. -/
theorem exists_dielectric_without_spectral_halfLine {α : ℝ} (hα : 0 < α) :
    ∃ ε : Space →ᵇ ℝ, IsDielectric ε α ∧ ∀ R : ℝ, ¬ Ici R ⊆ RealSpectrum ε := by
  obtain ⟨ε, hε, hgap⟩ := continuousDielectricCounterexample α hα
  exact ⟨ε, hε, hgap.no_halfLine⟩

/-- Direct negation of the continuous scalar Maxwell conjecture in
Ammari, Gao and Qiu, section 1.3(ii), for magnetic permeability one. -/
theorem not_continuous_scalar_maxwell_halfLine :
    ¬ ∀ ε : Space → ℝ, Continuous ε → InvariantUnder latticeTranslate ε →
      (∀ x, 0 < ε x) → ∃ R : ℝ, Ici R ⊆ RealSpectrum ε := by
  intro hall
  obtain ⟨ε, hε, hgap⟩ := exists_dielectric_without_spectral_halfLine (α := 1) zero_lt_one
  obtain ⟨R, hR⟩ := hall ε ε.continuous hε.1 hε.2.1
  exact hgap R hR

end Maxwell
