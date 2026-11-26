import MaxwellND

-- Both statements must be available as closed theorems.
example : MaxwellND.AllDimensionsCounterexample := MaxwellND.allDimensionsCounterexample

example : MaxwellND.ContinuousDielectricCounterexample 3 :=
  MaxwellND.threeDimensionalCounterexample

#print axioms MaxwellND.threeDimensionalCounterexample
#print axioms MaxwellND.exists_hill_seed_small
#print axioms MaxwellND.weakCodifferential_unbounded
#print axioms MaxwellND.realSpectrum_unbounded
#print axioms MaxwellND.isClosed_spectrum_graph_of_uniform_ellipticity
#print axioms MaxwellND.Cell.polynomial_frequency_count
#print axioms MaxwellND.Physical.plane_corrector_uniform

#print axioms MaxwellND.Cell.diagonalPairRegularity
#print axioms MaxwellND.Cell.eq_zero_of_diagonalPair_of_smoothRepresentative
#print axioms MaxwellND.Cell.eventually_noPair_oscillatoryMaterial_of_slowMaterial
#print axioms MaxwellND.Cell.periodic_quasimode_of_sharp_pair
#print axioms MaxwellND.Cell.exists_periodic_frequency_near_scalar_pair
#print axioms MaxwellND.counterexample_of_scalarCellSeeds
#print axioms MaxwellND.allDimensionsCounterexample
#print axioms MaxwellND.not_eventual_halfLine
