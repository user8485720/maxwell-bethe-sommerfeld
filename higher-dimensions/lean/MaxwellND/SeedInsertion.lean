import MaxwellND.SharpQuasimode
import MaxwellND.LocalizedPairs
import MaxwellND.CompressedScalarCellSeed
import MaxwellND.SeedStrip

/-! From one arbitrarily weak scalar cell gap to successively higher complete
gaps of a single continuous, uniformly positive, whole-space dielectric. -/
noncomputable section
namespace MaxwellND
open Filter Set MeasureTheory Cell SmoothComposite
open scoped BoundedContinuousFunction
local instance seedInsertionCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
variable {n : ℕ}

/-- Given smooth scalar cell seeds at every contrast, localize and reset
all exact Bloch pairs to the periodic fiber of the same composite. -/
theorem stripPeriodicQuasimodes_of_scalarCellSeeds (hn : 0 < n)
    (hseeds : ∀ t : ℝ, 0 < t → Nonempty (ScalarCellSeed n t)) : StripPeriodicQuasimodes n := by
  intro b hb t ht
  obtain ⟨S⟩ := hseeds t ht
  let s := S.toStripFamily b hb
  let a := Real.sqrt S.lower
  let B := Real.sqrt S.upper
  have ha : 0 < a := Real.sqrt_pos.mpr S.lower_pos
  have hab : a < B := Real.sqrt_lt_sqrt S.lower_pos.le S.lower_lt_upper
  obtain ⟨K,hK,hseed⟩ := S.exists_compressedSeedEstimate
  obtain ⟨N₀,hwidth⟩ := eventually_atTop.1 (S.toStripFamily_inv_width_eventually b hb)
  let C := collarCommutatorConstant n
  let L := (K*C)^(2*n)
  have hC : 0 ≤ C := collarCommutatorConstant_nonneg n
  have hL : 0 ≤ L := pow_nonneg (mul_nonneg hK.le hC) _
  have hcut (N : ℕ) (hN : max 1 N₀ ≤ N) (k : Symbol.Wavevector n)
      (hk : k ∈ Floquet.momentumBox 1) (ω : ℝ) (hw : ω ∈ Icc (a*N) (B*N))
      (H : Magnetic n) (E : Electric n) (hunit : ‖H‖+‖E‖=1)
      (hp : FrequencyPair k (s.material hb N) ω H E) :
      ∃ (U F : Magnetic n) (V G : Electric n), (∀ q, Alternating (U q)) ∧
        Exterior 0 V F ∧ Codifferential 0 U G ∧ ‖H‖-L/(N:ℝ)^n ≤ ‖U‖ ∧
        ‖F-(ω:ℂ) • U‖ + ‖G-(ω:ℂ) • s.material hb N V‖ ≤ (C*L)*Real.sqrt N/(N:ℝ)^n := by
    have hN' : 0 < N := by omega
    have hNp : 0 < (N:ℝ) := by exact_mod_cast hN'
    let f := integerRescale N s.seed
    have hf := integerRescale_periodic N s.periodic
    have hu : ∀ᵐ q ∂volume, |S.compressedCoefficient N q| ≤ s.upper := .of_forall fun q => by
      obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective (d := n) one_ne_zero q
      rw [ScalarCellSeed.compressedCoefficient_projection, abs_of_pos (S.positive _)]
      exact (s.seed_bounds ((N:ℝ) • x)).2
    have hs := hseed N hN' k hk ω hw s.upper hu
    have hω := (mul_pos ha hNp).trans_le hw.1
    obtain ⟨U,V,F,G,hAlt,hF,hG,hmag,hres⟩ := periodic_quasimode_of_sharp_pair
      (s.width_pos N) (s.width_le N) b f hb.1 hf (s.coefficient_abs hb N) hu hNp hK.le
      (hwidth N (by omega)) hunit.le hp hω.ne' hs
    exact ⟨U,F,V,G,hAlt,hF,hG,hmag,hres⟩
  obtain ⟨J,β,hβ,hq⟩ := s.periodicQuasimodes_of_localization hb hn ha (max 1 N₀) hcut
  exact ⟨s,J,a,B,β,C*L,ha,hab,hβ,mul_nonneg hC hL,hq⟩

/-- All subsequent insertions and the infinite limit use the scalar seed only
through its unit-cell weak gap and its size, smoothness and positivity. -/
theorem counterexample_of_scalarCellSeeds (hn : 2 ≤ n)
    (hseeds : ∀ t : ℝ, 0 < t → Nonempty (ScalarCellSeed n t)) :
    ContinuousDielectricCounterexample n :=
  counterexample_of_stripPeriodicQuasimodes hn
    (stripPeriodicQuasimodes_of_scalarCellSeeds (by omega) hseeds)

end MaxwellND
