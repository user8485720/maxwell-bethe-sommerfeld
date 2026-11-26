import MaxwellND.Insertion
import MaxwellND.Statement

/-! From a quantitative estimate for the spectrum of a compressed periodic
medium to an insertion for a smooth dielectric with vacuum collars. -/

noncomputable section
namespace MaxwellND
open Set
open scoped BoundedContinuousFunction

/-- For large integer compressions, a finite comparison set has size at most
`K * N^n`. The positive frequencies of the composite approach this set with
error `C * sqrt N / N^n`. A closed gap for that composite can be retained by
a smooth collared dielectric uniformly close to the starting one. -/
def CompositeFrequencyApproximation (n : ℕ) : Prop :=
  ∀ b : Space n →ᵇ ℝ, SmoothCollar b → ∀ t : ℝ, 0 < t →
    ∃ (N₀ : ℕ) (a B C K : ℝ) (c : ℕ → Space n → ℝ) (points : ℕ → Finset ℝ),
      0 < a ∧ a < B ∧ 0 ≤ C ∧ 0 ≤ K ∧
      (∀ N, N₀ ≤ N → ((points N).card : ℝ) ≤ K * (N : ℝ)^n) ∧
      (∀ N, N₀ ≤ N → ∀ ω : ℝ, ω^2 ∈ RealSpectrum (c N) → ω ∈ Icc (a*N) (B*N) →
        ∃ y ∈ points N, |ω-y| ≤ C * Real.sqrt N / (N : ℝ)^n) ∧
      (∀ N, N₀ ≤ N → ∀ l r : ℝ, 0 < l → l < r → Icc l r ⊆ (RealSpectrum (c N))ᶜ →
        ∃ b' : Space n →ᵇ ℝ, SmoothCollar b' ∧ dist b b' ≤ t ∧
          Icc l r ⊆ (RealSpectrum b')ᶜ)

/-- The exclusion concerns the actual whole-space squared-frequency spectrum
of the smooth perturbed material. -/
theorem finiteGapInsertion_of_compositeFrequencyApproximation {n : ℕ} (hn : 0 < n)
    (h : CompositeFrequencyApproximation n) : FiniteGapInsertion n := by
  intro b hb t ht R
  obtain ⟨N₀, a, B, C, K, c, points, ha, hab, hC, hK, hcount, hclose, hsmooth⟩ := h b hb t ht
  let modes (N : ℕ) : Set ℝ := {ω | ω^2 ∈ RealSpectrum (c N)}
  obtain ⟨N, l, r, hN, hsl, _, hlr, _, _, _, hgap⟩ :=
    insertion_above_every_frequency hn ha hab hC hK points modes hcount hclose
      (Real.sqrt (max R 0))
  have hl : 0 < l := (Real.sqrt_nonneg _).trans_lt hsl
  have hr := hl.trans hlr
  have hR : R < l^2 := (le_max_left _ _).trans_lt (by
    rw [← Real.sq_sqrt (le_max_right R 0)]
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _) hl.le).mpr hsl)
  have hsq := (sq_lt_sq₀ hl.le hr.le).mpr hlr
  have hex : Icc (l^2) (r^2) ⊆ (RealSpectrum (c N))ᶜ := by
    intro z hz hbad
    have hz₀ := (sq_nonneg l).trans hz.1
    have hfreq : Real.sqrt z ∈ Icc l r := by
      refine ⟨(sq_le_sq₀ hl.le (Real.sqrt_nonneg _)).mp ?_,
        (sq_le_sq₀ (Real.sqrt_nonneg _) hr.le).mp ?_⟩
      · simpa only [Real.sq_sqrt hz₀] using hz.1
      · simpa only [Real.sq_sqrt hz₀] using hz.2
    exact (Set.disjoint_left.mp hgap hfreq) (by
      change (Real.sqrt z)^2 ∈ RealSpectrum (c N)
      rwa [Real.sq_sqrt hz₀])
  obtain ⟨b', hb', hd, hg⟩ := hsmooth N hN _ _ (sq_pos_of_pos hl) hsq hex
  exact ⟨b', _, _, hb', hd, hR, hsq, hg⟩
end MaxwellND
