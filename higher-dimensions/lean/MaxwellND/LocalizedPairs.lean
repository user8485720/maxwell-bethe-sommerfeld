import MaxwellND.StripQuasimode

/-! A uniform bound on the magnetic mass lost at the faces turns the
localized, phase-reset pair into a periodic quasimode of nonvanishing norm. -/
noncomputable section
namespace MaxwellND.StripFamily
open Set MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace
variable {n : ℕ} {t : ℝ} {b : Space n →ᵇ ℝ}

/-- The exact positive Bloch frequencies give the bounded-norm periodic pairs
needed for the insertion theorem once a cutoff and phase reset have been made.
The two powers are the magnetic mass loss and the first-order residual. -/
theorem periodicQuasimodes_of_localization (s : StripFamily b t) (hb : SmoothCollar b)
    (hn : 0 < n) {a B L D : ℝ} (ha : 0 < a) (N₀ : ℕ)
    (hcut : ∀ N, N₀ ≤ N → ∀ k ∈ Floquet.momentumBox 1, ∀ ω ∈ Icc (a*N) (B*N),
      ∀ H E, ‖H‖+‖E‖=1 → Cell.FrequencyPair k (s.material hb N) ω H E →
        ∃ (U F : Cell.Magnetic n) (V G : Cell.Electric n), (∀ q, Cell.Alternating (U q)) ∧
          Cell.Exterior 0 V F ∧ Cell.Codifferential 0 U G ∧ ‖H‖-L/(N:ℝ)^n ≤ ‖U‖ ∧
          ‖F-(ω:ℂ) • U‖ + ‖G-(ω:ℂ) • s.material hb N V‖ ≤ D*Real.sqrt N/(N:ℝ)^n) :
    ∃ (N₁ : ℕ) (β : ℝ), 0 < β ∧
      ∀ N, N₁ ≤ N → ∀ ω ∈ s.frequencies hb N, ω ∈ Icc (a*N) (B*N) →
        ∃ (H F : Cell.Magnetic n) (E G : Cell.Electric n), (∀ q, Cell.Alternating (H q)) ∧
          Cell.Exterior 0 E F ∧ Cell.Codifferential 0 H G ∧ β ≤ ‖H‖ ∧
          ‖F-(ω:ℂ) • H‖ + ‖G-(ω:ℂ) • s.material hb N E‖ ≤ D*Real.sqrt N/(N:ℝ)^n := by
  let β₀ := Real.sqrt (2*s.lower)/(1+Real.sqrt (2*s.lower))
  have hβ₀ : 0 < β₀ := div_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) s.lower_pos)) (by positivity)
  obtain ⟨J,hJ⟩ := exists_nat_gt (2*L/β₀)
  refine ⟨max (max J N₀) 1,β₀/2,by positivity,?_⟩
  intro N hN ω hω hw
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNp : 0 < (N:ℝ) := zero_lt_one.trans_le hN1
  have hβN : 2*L/β₀ ≤ (N:ℝ)^n := calc
    _ ≤ (J:ℝ) := hJ.le
    _ ≤ N := by exact_mod_cast (show J ≤ N by omega)
    _ ≤ _ := by simpa only [pow_one] using pow_le_pow_right₀ hN1 (show 1 ≤ n by omega)
  have hsmall : L/(N:ℝ)^n ≤ β₀/2 := by
    apply (div_le_iff₀ (pow_pos hNp _)).mpr
    nlinarith [(div_le_iff₀ hβ₀).mp hβN]
  obtain ⟨k,hk,H,E,hH,hpair⟩ := hω
  have hco (u : Cell.Electric n) : s.lower*‖u‖^2 ≤ (inner ℂ (s.material hb N u) u).re := by
    have hsym := Cell.scalarMaterial_symmetric _ (s.measurable_coefficient hb N).aemeasurable
      (s.coefficient_abs hb N) u u
    change inner ℂ (s.material hb N u) u = inner ℂ u (s.material hb N u) at hsym
    rw [hsym]
    exact Cell.scalarMaterial_coercive _ _ _ (.of_forall fun q => (s.coefficient_bounds hb N q).1) u
  obtain ⟨H',E',hp,_,hunit,hmag⟩ := Cell.normalizedFrequencyPair_of_pair s.lower_pos
    ((mul_pos ha hNp).trans_le hw.1) hco hH hpair
  obtain ⟨U,F,V,G,hAlt,hF,hG,hloss,hdef⟩ := hcut N (by omega) k hk ω hw H' E' hunit hp
  exact ⟨U,F,V,G,hAlt,hF,hG,(by change β₀ ≤ ‖H'‖ at hmag; linarith),hdef⟩
end MaxwellND.StripFamily
