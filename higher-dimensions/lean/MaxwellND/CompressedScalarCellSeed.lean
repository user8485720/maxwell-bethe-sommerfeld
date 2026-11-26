import MaxwellND.PhysicalSeedEstimate
import MaxwellND.ScalarSeed

/-! The gap of a concrete smooth scalar seed supplies the compressed estimate
with whatever common bound is used for the composite and the seed. -/
noncomputable section
namespace MaxwellND.Cell

open Set MeasureTheory
open scoped BoundedContinuousFunction

local instance compressedScalarCellSeedCircleMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

variable {n : ℕ} {α : ℝ}

/-- The actual unit-cell torus function of the integer-rescaled seed. -/
def ScalarCellSeed.compressedCoefficient (S : ScalarCellSeed n α) (N : ℕ) : C(Torus n, ℝ) :=
  let hp := S.isDielectric.1
  let pN := SmoothComposite.physicalPeriodic_of_invariant (SmoothComposite.integerRescale_periodic N hp)
  realOnCell pN (SmoothComposite.integerRescale N S.coefficient).continuous

theorem ScalarCellSeed.compressedCoefficient_projection (S : ScalarCellSeed n α)
    (N : ℕ) (x : Space n) :
    S.compressedCoefficient N (Smooth.cellProjection 1 x) = S.coefficient ((N : ℝ) • x) :=
  realOnCell_projection _ _ _

theorem ScalarCellSeed.compressedCoefficient_abs (S : ScalarCellSeed n α)
    (N : ℕ) {M : ℝ} (hM : ∀ x, |S.coefficient x| ≤ M) :
    ∀ᵐ q ∂volume, |S.compressedCoefficient N q| ≤ M := .of_forall fun q => by
  obtain ⟨x, rfl⟩ := Smooth.cellProjection_surjective (d := n) one_ne_zero q
  rw [S.compressedCoefficient_projection]
  exact hM _

/-- The composite and the compressed seed agree on the torus strip where
the collar cutoff is supported. -/
theorem ScalarCellSeed.piecewiseCompositeOnTorus_eq_compressedCoefficient
    (S : ScalarCellSeed n α) (b : Space n →ᵇ ℝ)
    (hb : Maxwell.InvariantUnder latticeTranslate b) (N : ℕ) {w : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1/2) {x : Space n} (hx : x ∈ SmoothComposite.stripe w) :
    SmoothComposite.piecewiseCompositeOnTorus w b (SmoothComposite.integerRescale N S.coefficient)
      hb (SmoothComposite.integerRescale_periodic N S.isDielectric.1) (Smooth.cellProjection 1 x) =
      S.compressedCoefficient N (Smooth.cellProjection 1 x) := by
  rw [SmoothComposite.piecewiseCompositeOnTorus_projection hw hw', S.compressedCoefficient_projection]
  simp [SmoothComposite.piecewiseComposite, hx, SmoothComposite.integerRescale]

/-- The first-order bound needed in collar localization, for the actual
integer-rescaled scalar seed and any admissible upper material bound. -/
theorem ScalarCellSeed.exists_compressedSeedEstimate (S : ScalarCellSeed n α) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ), 0 < N → ∀ k ∈ Floquet.momentumBox 1,
      ∀ ω ∈ Icc (Real.sqrt S.lower * N) (Real.sqrt S.upper * N),
      ∀ (M : ℝ) (hM : ∀ᵐ q ∂volume, |S.compressedCoefficient N q| ≤ M),
        SeedEstimate k (scalarMaterial (S.compressedCoefficient N)
          (S.compressedCoefficient N).continuous.aemeasurable hM) ω (K / (N : ℝ)) := by
  let hp := S.isDielectric.1
  let p := SmoothComposite.physicalPeriodic_of_invariant hp
  let s := S.coefficient
  let t := realOnCell p s.continuous
  obtain ⟨q, _, hmin⟩ := (isCompact_univ : IsCompact (univ : Set (Torus n))).exists_isMinOn
    Set.univ_nonempty t.continuous.continuousOn
  let m := t q
  have hm : 0 < m := by
    obtain ⟨x, rfl⟩ := Smooth.cellProjection_surjective (d := n) one_ne_zero q
    change 0 < t (Smooth.cellProjection 1 x)
    rw [realOnCell_projection]
    exact S.positive x
  have hlo (x : Space n) : m ≤ s x := by
    have h := hmin (Set.mem_univ (Smooth.cellProjection 1 x))
    change m ≤ t (Smooth.cellProjection 1 x) at h
    rwa [realOnCell_projection] at h
  let a := Real.sqrt S.lower
  let b := Real.sqrt S.upper
  have ha : 0 < a := Real.sqrt_pos.2 S.lower_pos
  have hu : 0 ≤ S.upper := S.lower_pos.le.trans S.lower_lt_upper.le
  have hab : a ≤ b := Real.sqrt_le_sqrt S.lower_lt_upper.le
  have ha2 : a^2 = S.lower := Real.sq_sqrt S.lower_pos.le
  have hb2 : b^2 = S.upper := Real.sq_sqrt hu
  have hex : ∀ k ∈ Floquet.momentumBox 1, ∀ z ∈ Icc (a^2) (b^2), ∀ H E,
      Pair k (scalarMaterial t t.continuous.aemeasurable (realOnCell_aeBound p s.continuous))
        z H E → H = 0 ∧ E = 0 := by
    rw [ha2, hb2]
    exact S.no_pair
  obtain ⟨K, hK, hfold⟩ := exists_uniform_integerRescale_seedEstimate s hp hm hlo ha hab hex
  refine ⟨K, hK, ?_⟩
  intro N hN k hk ω hω M hM
  have hh := hfold N hN k hk ω hω
  let u := S.compressedCoefficient N
  let hu := realOnCell_aeBound (SmoothComposite.physicalPeriodic_of_invariant
    (SmoothComposite.integerRescale_periodic N hp)) (SmoothComposite.integerRescale N s).continuous
  change SeedEstimate k (scalarMaterial u u.continuous.aemeasurable hu) ω (K / (N : ℝ)) at hh
  change SeedEstimate k (scalarMaterial u u.continuous.aemeasurable hM) ω (K / (N : ℝ))
  have hmat : scalarMaterial u u.continuous.aemeasurable hu =
      scalarMaterial u u.continuous.aemeasurable hM :=
    scalarMaterial_eq_of_ae _ _ _ _ Filter.EventuallyEq.rfl
  rwa [hmat] at hh

end MaxwellND.Cell
