import MaxwellND.FiniteInsertion
import MaxwellND.Stability
import MaxwellND.Unbounded

/-! The remaining finite insertion problem for a single periodic scalar material. -/
noncomputable section
namespace MaxwellND
open Set
open scoped BoundedContinuousFunction
variable {n : ℕ}

/-- The only hypothesis is finite insertion for the physical whole-space graph.
Uniform stability and arbitrarily high spectral points follow for every
uniformly positive periodic continuous material in dimension at least two. -/
theorem counterexample_of_insertion (hn : 2 ≤ n) (h : FiniteGapInsertion n) :
    ContinuousDielectricCounterexample n := by
  apply counterexample_of_finite_insertion h
  · exact isClosed_spectrum_graph_of_continuous_material
      (fun a : Maxwell.PositivePeriodicCoefficient (@latticeTranslate n) => a.val)
      continuous_subtype_val (fun a => periodic_uniform_lower_bound a.val a.property.1 a.property.2)
  · rintro ε ⟨m, hm, hε⟩
    exact realSpectrum_unbounded hn ε hm hε

theorem counterexample_of_compositeFrequencyApproximation (hn : 2 ≤ n)
    (h : CompositeFrequencyApproximation n) : ContinuousDielectricCounterexample n :=
  counterexample_of_insertion hn
    (finiteGapInsertion_of_compositeFrequencyApproximation (by omega) h)
end MaxwellND
