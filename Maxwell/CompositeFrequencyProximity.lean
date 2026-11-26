import Maxwell.CellResidualFrequency
import Maxwell.PeriodFolding
import Maxwell.CollarQuasimode
import Maxwell.ScaledMaxwellPair
import Maxwell.CompositeInsertion

/-! # Exact periodic frequencies near localized composite quasimodes -/

noncomputable section
namespace Maxwell.Fiber

open Filter Set
open scoped InnerProductSpace

private theorem frequency_defect_budget {a B η D K : ℝ}
    (ha : 0 < a) (hη : 0 < η) (hD : 0 ≤ D) (hK : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop, ∀ ω ∈ Icc (a * (N : ℝ)) (B * (N : ℝ)),
      ∀ (r s H : ℝ), 0 ≤ r → 0 ≤ s → η ≤ H →
        r + s ≤ D / (Real.sqrt (N : ℝ)) ^ 13 →
      let ε := 1 / (Real.sqrt (N : ℝ)) ^ 9
      0 < ω ∧ 0 < ε ∧ ε < 1 / 2 ∧ 2 * (1 + ω ^ 2) * ε < ω ^ 2 ∧
        2 * s + K * r < ε * (H - s / ω ^ 2) ∧
        2 * (1 + ω ^ 2) * ε / ω ≤ (4 * B) / (Real.sqrt (N : ℝ)) ^ 7 := by
  let X := (2 + K) * D
  have hX : 0 ≤ X := mul_nonneg (by linarith) hD
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 4 (max a⁻¹ (2 * X / η)))
  filter_upwards [eventually_ge_atTop N₀] with N hN ω hω r s H hr hs hH hrs
  have hNreal : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlarge : max 4 (max a⁻¹ (2 * X / η)) < (N : ℝ) := hN₀.trans_le hNreal
  have hN₄ : (4 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hlarge.le
  have hNₐ : a⁻¹ ≤ (N : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hlarge.le)
  have hNη : 2 * X / η < (N : ℝ) :=
    (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hlarge)
  have hNp : 0 < (N : ℝ) := by linarith
  have hq : X / (N : ℝ) < η / 2 := by
    have hh := (div_lt_iff₀ hη).mp hNη
    apply (div_lt_iff₀ hNp).mpr
    linarith only [hh]
  have hω₁ : 1 ≤ ω := by
    calc
      1 = a * a⁻¹ := (mul_inv_cancel₀ ha.ne').symm
      _ ≤ a * (N : ℝ) := mul_le_mul_of_nonneg_left hNₐ ha.le
      _ ≤ ω := hω.1
  have hωp : 0 < ω := zero_lt_one.trans_le hω₁
  have hω₂ : 1 ≤ ω^2 := one_le_pow₀ hω₁
  let y := Real.sqrt (N : ℝ)
  let ε := 1 / y ^ 9
  change 0 < ω ∧ 0 < ε ∧ ε < 1/2 ∧ 2 * (1 + ω^2) * ε < ω^2 ∧
    2*s + K*r < ε * (H - s / ω^2) ∧ 2*(1 + ω^2)*ε / ω ≤ (4*B) / y^7
  have hy : 0 < y := Real.sqrt_pos.2 hNp
  have hy₂ : 2 ≤ y := by
    apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) hy.le).mp
    rw [show y^2 = (N : ℝ) from Real.sq_sqrt hNp.le]
    simpa only [show (2 : ℝ)^2 = 4 by norm_num] using hN₄
  have hy₁ : 1 ≤ y := (by norm_num : (1 : ℝ) ≤ 2).trans hy₂
  have hy_sq : y ^ 2 = (N : ℝ) := Real.sq_sqrt hNp.le
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεsmall : ε < 1/4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hy₂ 9
    dsimp only [ε]
    apply (div_lt_iff₀ (pow_pos hy _)).mpr
    norm_num at hh ⊢
    linarith
  have hsclose : s / ω ^ 2 < η / 2 := by
    calc
      _ ≤ s := div_le_self hs hω₂
      _ ≤ r + s := le_add_of_nonneg_left hr
      _ ≤ D / y ^ 13 := hrs
      _ ≤ D / y ^ 2 := div_le_div_of_nonneg_left hD (pow_pos hy 2)
        (pow_le_pow_right₀ hy₁ (by decide : 2 ≤ 13))
      _ ≤ X / (N : ℝ) := by
        rw [hy_sq]
        apply div_le_div_of_nonneg_right _ hNp.le
        dsimp only [X]
        nlinarith only [hD, mul_nonneg hK hD]
      _ < η / 2 := hq
  have hres : 2*s + K*r < ε * (H - s / ω^2) := by
    calc
      _ ≤ (2 + K) * (r + s) := by nlinarith only [hr, mul_nonneg hK hs]
      _ ≤ X / y^13 := by
        simpa only [X, mul_div_assoc] using mul_le_mul_of_nonneg_left hrs
          (show 0 ≤ 2 + K by linarith)
      _ ≤ X / y^11 := div_le_div_of_nonneg_left hX (pow_pos hy 11)
        (pow_le_pow_right₀ hy₁ (by decide : 11 ≤ 13))
      _ = ε * (X / (N : ℝ)) := by
        rw [← hy_sq, show (11 : ℕ) = 9 + 2 by decide, pow_add]
        dsimp only [ε]
        ring
      _ < ε * (H - s / ω^2) := mul_lt_mul_of_pos_left (by linarith only [hq, hH, hsclose]) hε
  have henergy : 2 * (1+ω^2) * ε < ω^2 := by
    calc
      _ ≤ (4 * ω^2) * ε := mul_le_mul_of_nonneg_right (by linarith only [hω₂]) hε.le
      _ < (4 * ω^2) * (1/4) := mul_lt_mul_of_pos_left hεsmall (by positivity)
      _ = _ := by ring
  refine ⟨hωp, hε, hεsmall.trans (by norm_num), henergy, hres, ?_⟩
  calc
    _ ≤ 4 * ω * ε := by
      apply (div_le_iff₀ hωp).mpr
      have hh := mul_le_mul_of_nonneg_right (show 2*(1+ω^2) ≤ 4*ω^2 by linarith) hε.le
      exact hh.trans_eq (by ring)
    _ ≤ 4 * (B * (N : ℝ)) * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hω.2 (by norm_num)) hε.le
    _ = _ := by
      rw [← hy_sq]
      dsimp only [ε]
      field_simp

/-- The spectral proximity step for the physical, unscaled electric field.
A bound of order `(sqrt N)⁻¹³` on the two pair defects, together with a fixed
magnetic mass, gives an exact frequency within `4*B / (sqrt N)^7`. -/
theorem eventually_exact_cell_frequency_of_pair_defects
    {γ a B η D K : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hη : 0 < η)
    (hD : 0 ≤ D) (hK : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop, ∀ ω ∈ Icc (a * (N : ℝ)) (B * (N : ℝ)),
      ∀ (k : Wave) (A T : CellL2 →L[ℂ] CellL2) (β : ℝ),
      (∀ u, A (T u) = u) → (∀ u, T (A u) = u) → IsSelfAdjoint T →
      0 < β → (∀ u, β * ‖u‖^2 ≤ (inner ℂ u (T u)).re) →
      ‖T‖ / Real.sqrt β ≤ K →
      ∀ (H E c d : CellL2), CellCurl γ k H c → CellCurl γ k E d →
      η ≤ ‖H‖ →
      ‖c - A E‖ + ‖d - ((ω^2 : ℝ) : ℂ) • H‖ ≤ D / (Real.sqrt (N : ℝ))^13 →
      ∃ ν : ℝ, 0 < ν ∧ ¬ NoCellMode γ k A ((ν^2 : ℝ) : ℂ) ∧
        |ω - ν| ≤ 4*B / (Real.sqrt (N : ℝ))^7 := by
  filter_upwards [frequency_defect_budget (B := B) ha hη hD hK] with N hbudget
    ω hω k A T β hAT hTA hTsa hβ hT hTK H E c d hc hd hH hres
  obtain ⟨hωp, hε, hsmall, henergy, hdefect, hproximity⟩ :=
    hbudget ω hω _ _ _ (norm_nonneg _) (norm_nonneg _) hH hres
  have hTK' := mul_le_mul_of_nonneg_right hTK (norm_nonneg (c - A E))
  obtain ⟨ν, hν, hclose, hmode⟩ := exists_cellMode_near_of_pair_defect hγ hAT hTA hTsa
    hβ hT hωp hε hsmall henergy hc hd ((add_le_add (le_refl _) hTK').trans_lt hdefect)
  exact ⟨ν, hν, hmode, (abs_sub_comm ω ν).trans_le (hclose.trans hproximity)⟩

end Maxwell.Fiber

namespace Maxwell

open Filter Set Fiber CollarSmoothing
open scoped BoundedContinuousFunction

private theorem seed_exclusion_on_squared_window
    (s : Space →ᵇ ℝ) (hp : Bloch.Periodic 1 (fun x => (s x : ℂ))) {a B : ℝ}
    (ha : 0 < a) (hab : a < B)
    (hgap : ∀ k ∈ Bloch.momentumBox 1, ∀ ω ∈ Icc a B,
      NoCellMode (2 * Real.pi) k (cellMaterial one_ne_zero s hp) ((ω ^ 2 : ℝ) : ℂ)) :
    ∀ k ∈ Bloch.momentumBox 1, ∀ z ∈ Icc (a ^ 2) (B ^ 2),
      NoCellMode (2 * Real.pi) k (cellMaterial one_ne_zero s hp) (z : ℂ) := by
  intro k hk z hz
  have hz₀ : 0 ≤ z := (sq_nonneg a).trans hz.1
  have hs := Real.sq_sqrt hz₀
  have hω : Real.sqrt z ∈ Icc a B := by
    refine ⟨(sq_le_sq₀ ha.le (Real.sqrt_nonneg z)).mp (by simpa only [hs] using hz.1), ?_⟩
    exact (sq_le_sq₀ (Real.sqrt_nonneg z) (ha.trans hab).le).mp (by simpa only [hs] using hz.2)
  simpa only [hs] using hgap k hk (Real.sqrt z) hω

private theorem normalized_squared_frequency_mem {a B ω : ℝ} {N : ℕ}
    (hN : 0 < N) (ha : 0 < a) (hω : ω ∈ Icc (a * (N : ℝ)) (B * (N : ℝ))) :
    (ω / (N : ℝ)) ^ 2 ∈ Icc (a ^ 2) (B ^ 2) := by
  have hNp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlo : a ≤ ω / (N : ℝ) := (le_div_iff₀ hNp).mpr hω.1
  have hhi : ω / (N : ℝ) ≤ B := (div_le_iff₀ hNp).mpr hω.2
  exact ⟨pow_le_pow_left₀ ha.le hlo 2, pow_le_pow_left₀ (ha.le.trans hlo) hhi 2⟩

/-- The collar localization and periodic spectral proximity premise used in the
finite frequency-gap insertion theorem. -/
theorem compositeSpectralProximity : CompositeSpectralProximity := by
  intro b s hb α hs hss a B ha hab hgap m M hm hM hbl hsl
  have hB : 0 < B := ha.trans hab
  let hp := blochPeriodic_of_invariant hs.1
  obtain ⟨Cseed, hCseed, hseed⟩ := uniform_cellPairBound_integerRescale s hp hm
    (fun x => (hsl x).1) (Z := Icc (a ^ 2) (B ^ 2)) isCompact_Icc
    (fun z hz => (pow_pos ha 2).trans_le hz.1)
    (seed_exclusion_on_squared_window s hp ha hab hgap)
  let K := m⁻¹ / Real.sqrt (M⁻¹)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨D, hD, hloc⟩ := eventually_sharpComposite_periodic_physical_quasimode
    (C := Cseed) (Emax := B / Real.sqrt m) hCseed.le (by positivity) hm hM
  have hprox := eventually_exact_cell_frequency_of_pair_defects
    (γ := 2 * Real.pi) (B := B) (η := 1/2) (D := D) (K := K)
    (by positivity) ha (by norm_num) hD hK
  refine ⟨4 * B, by positivity, ?_⟩
  filter_upwards [hloc, hprox, eventually_ge_atTop (1 : ℕ)] with N hlocal hfreq hN
  have hN₀ : 0 < N := hN
  intro hw hw' _
  dsimp only
  intro k hk ω hω hmode
  let sN := integerRescale N s
  let hsN := periodic_integerRescale N hs.1
  let hlN : ∀ x, sN x ∈ Icc m M := fun x => hsl ((N : ℝ) • x)
  let A := piecewiseCompositeCellMaterial hw hw' b sN hb.1 hsN hm hM hbl hlN
  let bounds := piecewiseCompositeMaterialBounds hw hw' b sN hb.1 hsN hm hM hbl hlN
  let z := (ω / (N : ℝ)) ^ 2
  have hz : z ∈ Icc (a ^ 2) (B ^ 2) := normalized_squared_frequency_mem hN₀ ha hω
  obtain ⟨H,E,hHnorm,hEbound,hcurlH,hcurlE⟩ :=
    exists_normalized_scaled_cellMode_of_not_noCellMode A hm bounds.coercive hN₀ ha.le hω hmode
  have hscaled := hseed N hN₀ (blochPeriodic_of_invariant hsN) k hk z hz
  obtain ⟨U, V, f, g, hU, hV, hmass, hres⟩ := hlocal hN₀ hw' b sN hb.1 hsN
    hbl hlN k (z : ℂ) hscaled H E hHnorm hEbound hcurlH hcurlE
  have henergy : (N : ℂ)^2 * (z : ℂ) = ((ω ^ 2 : ℝ) : ℂ) := by
    have he : (N : ℝ)^2 * z = ω ^ 2 := by
      dsimp only [z]
      have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₀.ne'
      field_simp
    exact_mod_cast he
  rw [henergy] at hV
  have hTK : ‖bounds.inverse‖ / Real.sqrt (M⁻¹) ≤ K :=
    div_le_div_of_nonneg_right bounds.inverse_norm_le (Real.sqrt_nonneg _)
  exact hfreq ω hω 0 A bounds.inverse (M⁻¹) bounds.rightInverse bounds.leftInverse
    bounds.inverse_selfAdjoint (inv_pos.mpr hM) bounds.inverse_coercive hTK
    U V (A V + f) ((((ω ^ 2 : ℝ) : ℂ) • U) + g) hU hV hmass (by
      simpa only [add_sub_cancel_left] using hres)

end Maxwell
