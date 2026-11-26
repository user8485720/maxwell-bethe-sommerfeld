import MaxwellND.SeedResidual
import MaxwellND.CompressedSeed
import MaxwellND.SmoothComposite
import MaxwellND.FloquetCell

/-! Uniform frequency estimate for the actual spatially compressed seed. -/
noncomputable section
namespace MaxwellND.Cell

open Set MeasureTheory
open scoped InnerProductSpace BoundedContinuousFunction
open Maxwell (InvariantUnder)

local instance physicalSeedEstimateCircleMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

variable {n : ℕ}

/-- The measurable scalar multiplier depends only on the coefficient's
almost-everywhere values, irrespective of chosen numerical bounds. -/
theorem scalarMaterial_eq_of_ae {a b : Torus n → ℝ}
    (ha : AEMeasurable a volume) (hb : AEMeasurable b volume) {M M' : ℝ}
    (hA : ∀ᵐ q ∂volume, |a q| ≤ M) (hB : ∀ᵐ q ∂volume, |b q| ≤ M')
    (heq : a =ᵐ[volume] b) :
    scalarMaterial a ha hA = scalarMaterial b hb hB := by
  apply ContinuousLinearMap.ext
  intro u
  apply (cellFourier n (Fin n)).injective
  apply Lp.ext
  filter_upwards [scalarMaterial_ae a ha hA u, scalarMaterial_ae b hb hB u, heq] with q h₁ h₂ h
  rw [h₁, h₂, h]

/-- Compression on the torus agrees with the descendant of the spatially
rescaled profile. -/
theorem compressedTorusScalar_eq_integerRescale (N : ℕ)
    (s : Space n →ᵇ ℝ) (hp : InvariantUnder latticeTranslate s) :
    compressedTorusScalar N (realOnCell (SmoothComposite.physicalPeriodic_of_invariant hp) s.continuous) =
      (realOnCell (SmoothComposite.physicalPeriodic_of_invariant
        (SmoothComposite.integerRescale_periodic N hp))
        (SmoothComposite.integerRescale N s).continuous : Torus n → ℝ) := by
  funext q
  obtain ⟨x, rfl⟩ := Smooth.cellProjection_surjective (d := n) one_ne_zero q
  rw [compressedTorusScalar_projection, realOnCell_projection, realOnCell_projection]
  rfl

/-- Uniform alternating-pair localization gain for the actual integer
rescalings of a positive periodic seed with an excluded energy interval. -/
theorem exists_uniform_integerRescale_seedEstimate
    (s : Space n →ᵇ ℝ) (hp : InvariantUnder latticeTranslate s)
    {m a b : ℝ} (hm : 0 < m) (hlo : ∀ x, m ≤ s x) (ha : 0 < a) (hab : a ≤ b)
    (hex : let t := realOnCell (SmoothComposite.physicalPeriodic_of_invariant hp) s.continuous
      ∀ k ∈ Floquet.momentumBox 1, ∀ z ∈ Icc (a^2) (b^2), ∀ H E,
        Pair k (scalarMaterial t t.continuous.aemeasurable
          (realOnCell_aeBound (SmoothComposite.physicalPeriodic_of_invariant hp) s.continuous))
          z H E → H = 0 ∧ E = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ), 0 < N → ∀ k ∈ Floquet.momentumBox 1,
      ∀ ω ∈ Icc (a*N) (b*N),
      let pN := SmoothComposite.physicalPeriodic_of_invariant (SmoothComposite.integerRescale_periodic N hp)
      let tN := realOnCell pN (SmoothComposite.integerRescale N s).continuous
      SeedEstimate k (scalarMaterial tN tN.continuous.aemeasurable
        (realOnCell_aeBound pN (SmoothComposite.integerRescale N s).continuous))
        ω (K / (N : ℝ)) := by
  let p := SmoothComposite.physicalPeriodic_of_invariant hp
  let t := realOnCell p s.continuous
  let hM := realOnCell_aeBound p s.continuous
  let A := scalarMaterial t t.continuous.aemeasurable hM
  have hs : IsSelfAdjoint A := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (scalarMaterial_symmetric t t.continuous.aemeasurable hM)
  have hlow : ∀ᵐ q ∂volume, m ≤ t q := .of_forall fun q => by
    obtain ⟨x, rfl⟩ := Smooth.cellProjection_surjective (d := n) one_ne_zero q
    rw [realOnCell_projection]
    exact hlo x
  have hco (E : Electric n) : m * ‖E‖^2 ≤ (inner ℂ (A E) E).re := by
    have he := hs.isSymmetric E E
    change inner ℂ (A E) E = inner ℂ E (A E) at he
    rw [he]
    exact scalarMaterial_coercive t t.continuous.aemeasurable hM hlow E
  obtain ⟨K, hK, hGap⟩ := exists_uniform_seedEstimate_of_no_pairs A hs hm hco
    (Floquet.isCompact_momentumBox 1) ha hab hex
  refine ⟨2*K, by positivity, ?_⟩
  intro N hN k hk ω hω
  dsimp only
  let pN := SmoothComposite.physicalPeriodic_of_invariant (SmoothComposite.integerRescale_periodic N hp)
  let tN := realOnCell pN (SmoothComposite.integerRescale N s).continuous
  let hMN := realOnCell_aeBound pN (SmoothComposite.integerRescale N s).continuous
  let ω₀ := ω / (N : ℝ)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hω₀ : ω₀ ∈ Icc a b := ⟨(le_div_iff₀ hN').2 hω.1, (div_le_iff₀ hN').2 hω.2⟩
  have hωeq : (N : ℝ) * ω₀ = ω := by dsimp only [ω₀]; field_simp
  have hk' : ∀ i, 0 ≤ k i ∧ k i ≤ 2 * Real.pi := fun i => by
    exact ⟨hk.1 i, by simpa only [div_one] using hk.2 i⟩
  have hh := seedEstimate_compressedScalar hN hk' t t.continuous.aemeasurable hM hK.le
    (fun q hq => hGap q ⟨fun i => (hq i).1, fun i => by simpa only [div_one] using (hq i).2⟩ ω₀ hω₀)
  have hmat : scalarMaterial (compressedTorusScalar N t)
      (compressedTorusScalar_measurable hN t.continuous.aemeasurable)
      (compressedTorusScalar_bound hN hM) = scalarMaterial tN tN.continuous.aemeasurable hMN := by
    apply scalarMaterial_eq_of_ae
    exact Filter.Eventually.of_forall (congrFun (compressedTorusScalar_eq_integerRescale N s hp))
  rw [hmat, hωeq] at hh
  exact hh

end MaxwellND.Cell
