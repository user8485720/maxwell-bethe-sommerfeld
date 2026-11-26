import Maxwell.CompositeMaterial
import Maxwell.CellFrequencyCount
import Maxwell.Insertion
import Maxwell.ScalarSeed

/-! # Finite gap insertion from physical frequency proximity -/

noncomputable section
namespace Maxwell

open Set Filter Fiber CollarSmoothing
open scoped BoundedContinuousFunction ContDiff InnerProductSpace Topology

/-- The inserted strip width at integer microfrequency `N`. -/
def insertionStripeWidth (N : ℕ) : ℝ := (Real.sqrt (N : ℝ))⁻¹

/-- A weak smooth unit-periodic seed with a closed positive frequency window
excluded from all exact Bloch cell kernels. -/
def UnitSmoothSeedGap : Prop :=
  ∀ α : ℝ, 0 < α → ∃ (s : Space →ᵇ ℝ) (hs : IsDielectric s α) (a B : ℝ),
    ContDiff ℝ ∞ (s : Space → ℝ) ∧ 0 < a ∧ a < B ∧
    ∀ k ∈ Bloch.momentumBox 1, ∀ freq ∈ Icc a B,
      NoCellMode (2 * Real.pi) k (cellMaterial one_ne_zero s (blochPeriodic_of_invariant hs.1))
        ((freq ^ 2 : ℝ) : ℂ)

/-- The localization and proximity statement for the actual sharp composite.
Only a sufficiently large integer scale is needed. The comparison frequency
belongs to the actual periodic fiber of the same sharp composite. -/
def CompositeSpectralProximity : Prop :=
  ∀ (b s : Space →ᵇ ℝ) (hb : SmoothCollarDielectric b) {α : ℝ} (hs : IsDielectric s α),
    ContDiff ℝ ∞ (s : Space → ℝ) → ∀ {a B : ℝ}, 0 < a → a < B →
    (∀ k ∈ Bloch.momentumBox 1, ∀ freq ∈ Icc a B,
      NoCellMode (2 * Real.pi) k (cellMaterial one_ne_zero s (blochPeriodic_of_invariant hs.1))
        ((freq ^ 2 : ℝ) : ℂ)) →
    ∀ {m M : ℝ} (hm : 0 < m) (hM : 0 < M) (hbl : ∀ x, b x ∈ Icc m M)
      (hsl : ∀ x, s x ∈ Icc m M),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (hw : 0 < insertionStripeWidth N) (hw' : insertionStripeWidth N ≤ 1 / 2),
        (∀ x ∈ stripe (insertionStripeWidth N), b x = 1) →
        let A := piecewiseCompositeCellMaterial hw hw' b (integerRescale N s) hb.1
          (periodic_integerRescale N hs.1) hm hM hbl (fun x => hsl ((N : ℝ) • x))
        ∀ k ∈ Bloch.momentumBox 1, ∀ freq ∈ Icc (a * N) (B * N),
          ¬ NoCellMode (2 * Real.pi) k A ((freq ^ 2 : ℝ) : ℂ) →
          ∃ ν : ℝ, 0 < ν ∧ ¬ NoCellMode (2 * Real.pi) 0 A ((ν ^ 2 : ℝ) : ℂ) ∧
            |freq - ν| ≤ C / (Real.sqrt (N : ℝ)) ^ 7

/-- The independently constructed scalar seed supplies the closed frequency window. -/
theorem unitSmoothSeedGap : UnitSmoothSeedGap := by
  intro α hα
  obtain ⟨s, hp, l, r, hs, hss, _, hl, hlr, hgap, _⟩ := exists_smooth_unit_scalar_seed hα
  refine ⟨s, hs, Real.sqrt l, Real.sqrt r, hss, Real.sqrt_pos.2 hl,
    Real.sqrt_lt_sqrt hl.le hlr, ?_⟩
  intro k hk freq hw
  have hfreq : 0 ≤ freq := (Real.sqrt_nonneg _).trans hw.1
  have hwl : l ≤ freq ^ 2 := by
    rw [← Real.sq_sqrt hl.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hw.1 2
  have hwr : freq ^ 2 ≤ r := by
    rw [← Real.sq_sqrt (hl.le.trans hlr.le)]
    exact pow_le_pow_left₀ hfreq hw.2 2
  exact hgap k hk (freq ^ 2) ⟨hwl, hwr⟩

private def countEnergyScale (m M B : ℝ) := M ^ 2 / m * B ^ 2 + 1
private def periodicFrequencyCountConstant (m M B : ℝ) :=
  3 * (2 * (Real.sqrt (countEnergyScale m M B) / (2 * Real.pi)) + 3) ^ 3

private theorem periodic_countConstant_nonneg (m M B : ℝ) :
    0 ≤ periodicFrequencyCountConstant m M B := by
  unfold periodicFrequencyCountConstant
  positivity

private theorem actual_periodic_frequency_finset {m M B : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hB : 0 ≤ B) (A : CellL2 →L[ℂ] CellL2) (hAn : ‖A‖ ≤ M)
    (hAs : IsSelfAdjoint A) (hAc : ∀ u, m * ‖u‖^2 ≤ (inner ℂ u (A u)).re)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ F : Finset ℝ,
      (∀ ν : ℝ, ν ∈ F ↔ ν ∈ Ioc 0 (B * N) ∧ ¬ NoCellMode (2 * Real.pi) 0 A ((ν ^ 2 : ℝ) : ℂ)) ∧
      (F.card : ℝ) ≤ periodicFrequencyCountConstant m M B * (N : ℝ) ^ 3 := by
  classical
  let G := countEnergyScale m M B
  let R := G * (N : ℝ) ^ 2
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hG : 0 < G := by unfold G countEnergyScale; positivity
  have ha : 0 < 2 * Real.pi := by positivity
  have hR : ‖A‖ ^ 2 / m * (B * N) ^ 2 < R := by
    have hA₂ := pow_le_pow_left₀ (norm_nonneg A) hAn 2
    have hcoeff := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hA₂ hm.le) (sq_nonneg B)
    have hlt := mul_lt_mul_of_pos_right (show ‖A‖ ^ 2 / m * B ^ 2 < G from
      hcoeff.trans_lt (lt_add_one _)) (sq_pos_of_pos (zero_lt_one.trans_le hNr))
    simpa only [R, mul_pow, mul_assoc] using hlt
  obtain ⟨hfin, hcard⟩ := finite_positiveCellFrequencies_le_lowModes
    (W := B * N) ha 0 A hm (mul_nonneg hB hN0) hAc hAs.isSymmetric hR
  let F := hfin.toFinset
  refine ⟨F, fun ν => hfin.mem_toFinset, ?_⟩
  have hFcard : F.card ≤ 3 * (lowModes ha 0 R).card := by
    simpa only [F, ← Set.ncard_eq_toFinset_card _ hfin] using hcard
  let J : ℤ := ⌈Real.sqrt R / (2 * Real.pi)⌉
  have hJ0 : 0 ≤ J := Int.ceil_nonneg (div_nonneg (Real.sqrt_nonneg _) ha.le)
  have hJcast : ((J.toNat : ℕ) : ℝ) = (J : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hJ0
  have hsqrt : Real.sqrt R = Real.sqrt G * (N : ℝ) := by
    dsimp only [R]
    rw [Real.sqrt_mul hG.le, Real.sqrt_sq hN0]
  let D := Real.sqrt G / (2 * Real.pi)
  have hJ : (J : ℝ) ≤ D * (N : ℝ) + 1 := by
    calc
      _ ≤ Real.sqrt R / (2 * Real.pi) + 1 := (Int.ceil_lt_add_one _).le
      _ = D * (N : ℝ) + 1 := by rw [hsqrt, mul_div_right_comm]
  have hbox : (2 * (J.toNat : ℝ) + 1) ≤ (2 * D + 3) * (N : ℝ) := by
    rw [hJcast]
    nlinarith only [hJ, hNr]
  have hcube := card_lowModes_zero_le_cube ha R
  have hnat : F.card ≤ 3 * (2 * J.toNat + 1) ^ 3 :=
    hFcard.trans (Nat.mul_le_mul_left 3 hcube)
  have hreal : (F.card : ℝ) ≤ 3 * (2 * (J.toNat : ℝ) + 1) ^ 3 := by exact_mod_cast hnat
  calc
    _ ≤ 3 * (2 * (J.toNat : ℝ) + 1) ^ 3 := hreal
    _ ≤ 3 * (((2 * D + 3) * (N : ℝ)) ^ 3) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hbox 3) (by norm_num)
    _ = periodicFrequencyCountConstant m M B * (N : ℝ) ^ 3 := by
      unfold periodicFrequencyCountConstant D G
      rw [mul_pow, mul_assoc]

set_option maxHeartbeats 1200000 in
/-- The cubic count leaves a closed gap in the sharp composite. The explicit
collared approximants keep that gap and stay within the insertion tolerance. -/
theorem finiteGapInsertion_of_seed_and_proximity
    (hseed : UnitSmoothSeedGap) (hprox : CompositeSpectralProximity) : FiniteGapInsertion := by
  classical
  intro b hb t ht E₀
  obtain ⟨s, hs, a, B, hss, ha, hab, hgap⟩ := hseed t ht
  obtain ⟨mb, hmb, hbl₀⟩ := periodic_uniform_lower_bound b hb.1 hb.2.1
  obtain ⟨ms, hms, hsl₀⟩ := periodic_uniform_lower_bound s hs.1 hs.2.1
  let m := min mb ms
  let M := max ‖b‖ ‖s‖ + 1
  have hm : 0 < m := lt_min hmb hms
  have hM : 0 < M := by
    dsimp [M]
    linarith [(norm_nonneg b).trans (le_max_left ‖b‖ ‖s‖)]
  have hib (x : Space) : b x ∈ Icc m M := by
    refine ⟨(min_le_left _ _).trans (hbl₀ x), ?_⟩
    have hx : b x ≤ ‖b‖ := (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using b.norm_coe_le_norm x)
    exact hx.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have his (x : Space) : s x ∈ Icc m M := by
    refine ⟨(min_le_right _ _).trans (hsl₀ x), ?_⟩
    have hx : s x ≤ ‖s‖ := (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using s.norm_coe_le_norm x)
    exact hx.trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hcontrast (x : Space) : |s x - 1| ≤ t := by
    have h := BoundedContinuousFunction.dist_coe_le_dist
      (f := s) (g := BoundedContinuousFunction.const Space 1) x
    exact (show |s x - 1| ≤ _ by
      simpa only [Real.dist_eq, BoundedContinuousFunction.const_apply] using h).trans hs.2.2.le
  obtain ⟨r₀, hr₀, _, hflat₀⟩ := exists_vacuum_stripe b hb
  obtain ⟨C, hC, hproxN⟩ := hprox b s hb hs hss ha hab hgap hm hM hib his
  have hscale : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hstripe : Tendsto insertionStripeWidth atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hscale
  have hshrinks : ∀ᶠ N : ℕ in atTop,
      insertionStripeWidth N < r₀ ∧ insertionStripeWidth N ≤ 1 / 2 :=
    (hstripe.eventually_lt_const hr₀).and
      ((hstripe.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).mono fun _ h => h.le)
  have herror : ∀ᶠ N : ℕ in atTop, C / (Real.sqrt (N : ℝ)) ^ 7 ≤ 1 := by
    filter_upwards [(tendsto_atTop.mp hscale) (max 1 C)] with N hN
    have hS : 1 ≤ Real.sqrt (N : ℝ) := (le_max_left _ _).trans hN
    have hS₀ : 0 < Real.sqrt (N : ℝ) := zero_lt_one.trans_le hS
    apply (div_le_iff₀ (pow_pos hS₀ 7)).mpr
    rw [one_mul, pow_succ]
    exact (le_max_right _ _).trans (hN.trans
      (le_mul_of_one_le_left hS₀.le (one_le_pow₀ hS)))
  obtain ⟨N₀, hvalid⟩ := eventually_atTop.mp
    (hproxN.and ((eventually_ge_atTop (1 : ℕ)).and (hshrinks.and herror)))
  have hNat (N : ℕ) (hN : N₀ ≤ N) : 1 ≤ N := (hvalid N hN).2.1
  have hw (N : ℕ) (hN : N₀ ≤ N) : 0 < insertionStripeWidth N :=
    inv_pos.mpr (Real.sqrt_pos.2 (by exact_mod_cast (show 0 < N from hNat N hN)))
  have hw' (N : ℕ) (hN : N₀ ≤ N) : insertionStripeWidth N ≤ 1 / 2 :=
    (hvalid N hN).2.2.1.2
  have hflat (N : ℕ) (hN : N₀ ≤ N) : ∀ x ∈ stripe (insertionStripeWidth N), b x = 1 := by
    intro x hx
    obtain ⟨i, k, hk⟩ := hx
    exact hflat₀ x ⟨i, k, hk.trans (hvalid N hN).2.2.1.1⟩
  let A (N : ℕ) (hN : N₀ ≤ N) := piecewiseCompositeCellMaterial (hw N hN) (hw' N hN) b
    (integerRescale N s) hb.1 (periodic_integerRescale N hs.1) hm hM hib
    (fun x => his ((N : ℝ) • x))
  let K := periodicFrequencyCountConstant m M (B + 1)
  have hK : 0 ≤ K := periodic_countConstant_nonneg _ _ _
  have hcountData (N : ℕ) (hN : N₀ ≤ N) :
      ∃ F : Finset ℝ,
        (∀ ν : ℝ, ν ∈ F ↔ ν ∈ Ioc 0 ((B + 1) * N) ∧
          ¬ NoCellMode (2 * Real.pi) 0 (A N hN) ((ν ^ 2 : ℝ) : ℂ)) ∧
        (F.card : ℝ) ≤ K * (N : ℝ) ^ 3 := by
    have hmat := piecewiseCompositeMaterialBounds (hw N hN) (hw' N hN) b
      (integerRescale N s) hb.1 (periodic_integerRescale N hs.1) hm hM hib
      (fun x => his ((N : ℝ) • x))
    exact actual_periodic_frequency_finset hm hM (by linarith) (A N hN)
      hmat.norm_le hmat.selfAdjoint hmat.coercive N (hNat N hN)
  choose F hF hFcard using hcountData
  let points (N : ℕ) : Finset ℝ := if hN : N₀ ≤ N then F N hN else ∅
  let modes (N : ℕ) : Set ℝ := if hN : N₀ ≤ N then
    {freq | ∃ k ∈ Bloch.momentumBox 1, ¬ NoCellMode (2 * Real.pi) k (A N hN) ((freq ^ 2 : ℝ) : ℂ)}
    else ∅
  have hcount (N : ℕ) (_ : 1 ≤ N) : ((points N).card : ℝ) ≤ K * (N : ℝ)^3 := by
    by_cases hN : N₀ ≤ N
    · simpa only [points, dif_pos hN] using hFcard N hN
    · simp only [points, dif_neg hN, Finset.card_empty, Nat.cast_zero]
      positivity
  have hclose (N : ℕ) (hN₁ : 1 ≤ N) (freq : ℝ) (hfreq : freq ∈ modes N)
      (hwin : freq ∈ Icc (a * N) (B * N)) :
      ∃ ν ∈ points N, |freq - ν| ≤ C / (Real.sqrt (N : ℝ))^7 := by
    by_cases hN : N₀ ≤ N
    · simp only [modes, dif_pos hN, mem_setOf_eq] at hfreq
      obtain ⟨k, hk, hmode⟩ := hfreq
      obtain ⟨ν, hν₀, hνmode, hnear⟩ :=
        (hvalid N hN).1 (hw N hN) (hw' N hN) (hflat N hN) k hk freq hwin hmode
      refine ⟨ν, ?_, hnear⟩
      simp only [points, dif_pos hN, hF N hN ν]
      have hδ := (hvalid N hN).2.2.2
      have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN₁
      have hνtop : ν ≤ (B + 1) * N := by
        nlinarith only [(abs_le.mp hnear).1, hδ, hN', hwin.2]
      exact ⟨⟨hν₀, hνtop⟩, hνmode⟩
    · simp [modes, hN] at hfreq
  let E := max (Real.sqrt (max E₀ 0)) (B * (N₀ : ℝ))
  obtain ⟨N, l, r, hEl, _, hlr, hrN, _, _, hgapFreq⟩ :=
    insertion_above_every_frequency ha hab hC hK points modes hcount hclose E
  have hN : N₀ ≤ N := by
    by_contra! h
    have h' : (N : ℝ) ≤ N₀ := by exact_mod_cast h.le
    have hmul := mul_le_mul_of_nonneg_left h' ((ha.trans hab).le)
    have hE : B * (N₀ : ℝ) ≤ E := le_max_right _ _
    linarith
  have hsl : Real.sqrt (max E₀ 0) < l := (le_max_left _ _).trans_lt hEl
  have hl : 0 < l := (Real.sqrt_nonneg _).trans_lt hsl
  have hr : 0 < r := hl.trans hlr
  have hE₀ : E₀ < l^2 := (le_max_left _ _).trans_lt (by
    rw [← Real.sq_sqrt (le_max_right E₀ 0)]
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _) hl.le).mpr hsl)
  have hexcl (k : Wave) (hk : k ∈ Bloch.momentumBox 1) (z : ℝ) (hz : z ∈ Icc (l ^ 2) (r ^ 2)) :
      NoCellMode (2 * Real.pi) k (A N hN) (z : ℂ) := by
    have hz₀ : 0 ≤ z := (sq_nonneg _).trans hz.1
    have hfreq : Real.sqrt z ∈ Icc l r := by
      refine ⟨(sq_le_sq₀ hl.le (Real.sqrt_nonneg _)).mp ?_,
        (sq_le_sq₀ (Real.sqrt_nonneg _) hr.le).mp ?_⟩
      · simpa only [Real.sq_sqrt hz₀] using hz.1
      · simpa only [Real.sq_sqrt hz₀] using hz.2
    by_contra hbad
    refine (Set.disjoint_left.mp hgapFreq hfreq) ?_
    simp only [modes, dif_pos hN, mem_setOf_eq]
    exact ⟨k, hk, by simpa only [Real.sq_sqrt hz₀] using hbad⟩
  obtain ⟨j, hjcol, hjdist, _, hjres⟩ :=
    (eventually_smoothComposite_integerRescale_retains (hw N hN) (hw' N hN) b s N hb hs.1 hss
      (hflat N hN) ht.le hcontrast hm hM hib his isCompact_Icc
      (fun z hz => (sq_pos_of_pos hl).trans_le hz.1) hexcl).exists
  refine ⟨smoothComposite (insertionStripeWidth N) b (integerRescale N s) j, l^2, r^2, hjcol,
    by simpa only [dist_comm] using hjdist, hE₀, (sq_lt_sq₀ hl.le hr.le).mpr hlr, ?_⟩
  intro z hz
  exact not_not_intro (hjres z hz)

/-- With the scalar seed constructed, only exact frequency proximity remains
as a premise of the physical finite gap insertion theorem. -/
theorem finiteGapInsertion_of_compositeSpectralProximity
    (hprox : CompositeSpectralProximity) : FiniteGapInsertion :=
  finiteGapInsertion_of_seed_and_proximity unitSmoothSeedGap hprox

end Maxwell
