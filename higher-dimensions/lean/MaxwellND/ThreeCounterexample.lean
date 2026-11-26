import MaxwellND.Statement
import MaxwellND.Three
import Maxwell.Counterexample

/-! Transport of the audited three-dimensional construction to the two-form target. -/
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
namespace MaxwellND
open Set

/-- With three spatial coordinates the Hodge star identifies the weak graphs.
The earlier finite insertion theorem therefore gives the new bounded-component
statement, including both spectral endpoints of the component being finite. -/
theorem threeDimensionalCounterexample : ContinuousDielectricCounterexample 3 := by
  have hS : @RealSpectrum 3 = Maxwell.RealSpectrum := funext Three.realSpectrum_eq
  apply counterexample_of_finite_insertion
  · unfold FiniteGapInsertion
    rw [hS]
    exact Maxwell.finiteGapInsertion_of_compositeSpectralProximity Maxwell.compositeSpectralProximity
  · rw [hS]
    exact Maxwell.isClosed_spectrum_graph_of_uniform_ellipticity Maxwell.latticeTranslate
      (fun a => Maxwell.periodic_uniform_lower_bound a.val a.property.1 a.property.2)
  · intro ε hε
    obtain ⟨m, hm, hε⟩ := hε
    rw [hS]
    exact Maxwell.realSpectrum_unbounded ε hm hε

end MaxwellND
