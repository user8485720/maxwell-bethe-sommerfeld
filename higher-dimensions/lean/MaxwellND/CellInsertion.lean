import MaxwellND.StripFamily
import MaxwellND.CellEstimate
import MaxwellND.CellMass
import MaxwellND.Reduction

/-! A sharp strip composite is used only in the cell. Exact-cell frequency
proximity to its own periodic fiber suffices for a whole-space insertion. -/
noncomputable section
namespace MaxwellND
open Filter MeasureTheory Set SmoothComposite
open scoped NNReal BoundedContinuousFunction Topology InnerProductSpace
local instance cellInsertionCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
variable {n : ℕ}

/-- Absence of scalar cell modes yields the whole-space resolvent throughout the interval. -/
theorem realResolvent_of_scalar_cell_exclusion (ε : Space n →ᵇ ℝ)
    (hp : Maxwell.InvariantUnder latticeTranslate ε) (a : Cell.Torus n → ℝ)
    (ha : AEMeasurable a volume) {m M l r : ℝ} (hm : 0 < m)
    (hε : ∀ x, m ≤ ε x) (hA : ∀ᵐ q ∂volume, |a q| ≤ M)
    (hpull : ∀ x, a (Smooth.cellProjection 1 x) = ε x)
    (hl : 0 < l) (hex : ∀ k ∈ Floquet.momentumBox 1, ∀ z ∈ Icc l r, ∀ H E,
      Cell.Pair k (Cell.scalarMaterial a ha hA) z H E → H = 0 ∧ E = 0) :
    ∀ z ∈ Icc l r, RealResolvent ε z := by
  let A := Cell.scalarMaterial a ha hA
  have hs : IsSelfAdjoint A := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (Cell.scalarMaterial_symmetric a ha hA)
  have hlo : ∀ᵐ q ∂volume, m ≤ a q := .of_forall fun q => by
    obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective (d := n) one_ne_zero q
    rw [hpull]
    exact hε x
  have hco (E : Cell.Electric n) : m * ‖E‖^2 ≤ (inner ℂ (A E) E).re := by
    have h := hs.isSymmetric E E
    change inner ℂ (A E) E = inner ℂ E (A E) at h
    rw [h]
    exact Cell.scalarMaterial_coercive a ha hA hlo E
  obtain ⟨C,hC,he⟩ := Cell.exists_uniform_pair_estimate A hs hm hco
    (Floquet.isCompact_momentumBox 1) hl hex
  let c : ℝ≥0 := ⟨C,hC.le⟩
  have hper := Cell.real_periodic_complex (physicalPeriodic_of_invariant hp)
  intro z hz
  apply Floquet.realResolvent_of_uniform_cell_estimate (by norm_num) ε hm hε hper z (2*c)
  apply Floquet.uniformPairEstimate_of_cellPairEstimate ε hper a ha hA hpull z c
  exact fun k hk => he k hk z hz

namespace StripFamily
variable {b : Space n →ᵇ ℝ} {t : ℝ} (s : StripFamily b t) (hb : SmoothCollar b)

theorem noPair_of_gap (N : ℕ) {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r)
    (hg : Disjoint (Icc l r) (s.frequencies hb N)) :
    ∀ k ∈ Floquet.momentumBox 1, ∀ z ∈ Icc (l^2) (r^2), ∀ H E,
      Cell.Pair k (s.material hb N) z H E → H = 0 ∧ E = 0 := by
  intro k hk z hz H E hpair
  have hz₀ := (sq_nonneg l).trans hz.1
  have hω : Real.sqrt z ∈ Icc l r := by
    refine ⟨(sq_le_sq₀ hl.le (Real.sqrt_nonneg _)).mp ?_,
      (sq_le_sq₀ (Real.sqrt_nonneg _) (hl.le.trans hlr)).mp ?_⟩
    · simpa only [Real.sq_sqrt hz₀] using hz.1
    · simpa only [Real.sq_sqrt hz₀] using hz.2
  have hH : H = 0 := by
    by_contra hh
    exact (Set.disjoint_left.mp hg hω) ⟨k,hk,H,E,hh,by rwa [Real.sq_sqrt hz₀]⟩
  refine ⟨hH, ?_⟩
  have he : s.material hb N E = 0 := by
    apply lp.ext
    funext q
    have hq := hpair.1 q
    rw [hH] at hq
    exact hq.symm.trans (map_zero _)
  have hpos := Cell.scalarMaterial_coercive _ (s.measurable_coefficient hb N).aemeasurable (s.coefficient_abs hb N)
    (Filter.Eventually.of_forall fun q => (s.coefficient_bounds hb N q).1) E
  change s.lower * ‖E‖^2 ≤ (inner ℂ E (s.material hb N E)).re at hpos
  rw [he, inner_zero_right, Complex.zero_re] at hpos
  by_contra hn
  exact (mul_pos s.lower_pos (sq_pos_of_pos (norm_pos_iff.mpr hn))).not_ge hpos

/-- A closed gap of the sharp composite cell survives in a smooth collared
material throughout physical space and within the original perturbation budget. -/
theorem retained_gap (ht : 0 ≤ t) (N : ℕ) {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r)
    (hg : Disjoint (Icc l r) (s.frequencies hb N)) :
    ∃ ε : Space n →ᵇ ℝ, SmoothCollar ε ∧ dist b ε ≤ t ∧
      Icc (l^2) (r^2) ⊆ (RealSpectrum ε)ᶜ := by
  let f := integerRescale N s.seed
  have hf := integerRescale_periodic N s.periodic
  let ε := smoothComposite (s.width N) b f
  let a := smoothCompositeOnTorus (s.width N) b f hb.1 hf
  have hs (x : Space n) : f x ∈ Icc s.lower s.upper := s.seed_bounds ((N:ℝ) • x)
  have hI (j : ℕ) (q : Cell.Torus n) : a j q ∈ Icc s.lower s.upper :=
    smoothCompositeOnTorus_mem_Icc _ _ _ _ _ _ s.background_bounds hs q
  have hu (j : ℕ) : ∀ᵐ q ∂volume, |a j q| ≤ s.upper := .of_forall fun q => by
    rw [abs_of_nonneg (s.lower_pos.le.trans (hI j q).1)]
    exact (hI j q).2
  have hM := s.lower_pos.le.trans ((s.background_bounds 0).1.trans (s.background_bounds 0).2)
  have hsq := (sq_le_sq₀ hl.le (hl.le.trans hlr)).mpr hlr
  have he := Cell.eventually_noPair_of_scalar_smoothing s.lower_pos hM
    (fun j => (a j).continuous.aemeasurable) (s.measurable_coefficient hb N).aemeasurable
    (fun j => Filter.Eventually.of_forall fun q => (hI j q).1) hu (s.coefficient_abs hb N)
    (smoothCompositeOnTorus_tendsto_ae (s.width_pos N) (s.width_le N) b f hb.1 hf)
    (Floquet.isCompact_momentumBox 1) (sq_pos_of_pos hl) hsq (s.noPair_of_gap hb N hl hlr hg)
  obtain ⟨j,hj⟩ := he.exists
  obtain ⟨hcoll,hdist⟩ := smoothComposite_integerRescale_collared (s.width_pos N) (s.width_le N)
    b s.seed N j hb s.periodic s.smooth (fun x => s.lower_pos.trans_le (s.seed_bounds x).1)
    (s.flat N) ht s.contrast
  refine ⟨ε j,hcoll,(dist_comm b (ε j)).trans_le hdist,?_⟩
  intro z hz hspectrum
  apply hspectrum
  exact realResolvent_of_scalar_cell_exclusion (ε j) hcoll.1 (a j) (a j).continuous.aemeasurable
    s.lower_pos (fun x => (smoothComposite_mem_Icc _ _ _ _ s.background_bounds hs x).1)
    (hu j) (smoothCompositeOnTorus_projection _ _ _ _ _ j) (sq_pos_of_pos hl) hj z hz

end StripFamily

/-- Every exact Bloch frequency in the chosen window is close to a periodic
frequency of the identical compressed composite, uniformly in compression. -/
def StripFrequencyProximity (n : ℕ) : Prop :=
  ∀ b : Space n →ᵇ ℝ, ∀ hb : SmoothCollar b, ∀ t : ℝ, 0 < t →
    ∃ (s : StripFamily b t) (N₀ : ℕ) (a B U C : ℝ), 0 < a ∧ a < B ∧ 0 ≤ C ∧
      ∀ N, N₀ ≤ N → ∀ ω ∈ s.frequencies hb N, ω ∈ Icc (a*N) (B*N) →
        ∃ ν ∈ Cell.positiveFrequencies 0 (s.material hb N) (U*N),
          |ω-ν| ≤ C * Real.sqrt N / (N : ℝ)^n

theorem finiteGapInsertion_of_stripFrequencyProximity (hn : 0 < n)
    (h : StripFrequencyProximity n) : FiniteGapInsertion n := by
  classical
  intro b hb t ht R
  obtain ⟨s,N₀,a,B,U,C,ha,hab,hC,hclose⟩ := h b hb t ht
  obtain ⟨K,hK,hF⟩ := s.cutoff_count hb U
  let points (N : ℕ) : Finset ℝ := if hN : 1 ≤ N then (hF N hN).choose else ∅
  have spec (N : ℕ) (hN : 1 ≤ N) : (↑(points N) : Set ℝ) =
      Cell.positiveFrequencies 0 (s.material hb N) (U*N) ∧ ((points N).card : ℝ) ≤ K*(N:ℝ)^n := by
    simpa only [points, dif_pos hN] using (hF N hN).choose_spec
  obtain ⟨N,l,r,_,hsl,_,hlr,_,_,_,hgap⟩ :=
    insertion_above_every_frequency (N₀ := max N₀ 1) hn ha hab hC hK points (s.frequencies hb)
      (fun N hN => (spec N ((le_max_right _ _).trans hN)).2) (fun N hN ω hω hw => by
        obtain ⟨ν,hν,hd⟩ := hclose N ((le_max_left _ _).trans hN) ω hω hw
        exact ⟨ν, (show ν ∈ (↑(points N) : Set ℝ) from
          ((spec N ((le_max_right _ _).trans hN)).1.symm ▸ hν)), hd⟩) (Real.sqrt (max R 0))
  have hl : 0 < l := (Real.sqrt_nonneg _).trans_lt hsl
  obtain ⟨ε,hε,hd,hreal⟩ := s.retained_gap hb ht.le N hl hlr.le hgap
  refine ⟨ε,l^2,r^2,hε,hd,?_,(sq_lt_sq₀ hl.le (hl.trans hlr).le).mpr hlr,hreal⟩
  calc R ≤ max R 0 := le_max_left _ _
       _ = (Real.sqrt (max R 0))^2 := (Real.sq_sqrt (le_max_right R 0)).symm
       _ < l^2 := (sq_lt_sq₀ (Real.sqrt_nonneg _) hl.le).mpr hsl

theorem counterexample_of_stripFrequencyProximity (hn : 2 ≤ n) (h : StripFrequencyProximity n) :
    ContinuousDielectricCounterexample n :=
  counterexample_of_insertion hn (finiteGapInsertion_of_stripFrequencyProximity (by omega) h)
end MaxwellND
