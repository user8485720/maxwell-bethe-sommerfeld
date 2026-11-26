import Maxwell.PoleAdmission

/-! Native-period pole estimates in arbitrary finite dimension. -/

noncomputable section
namespace MaxwellND

open Set Maxwell
open scoped BoundedContinuousFunction BigOperators

variable {d : ℕ}

abbrev PoleLabel (d T : ℕ) := Fin (d + 1) × (Fin d → Fin (T + 3))

theorem poleLabel_card (d T : ℕ) :
    Fintype.card (PoleLabel d T) = (d + 1) * (T + 3) ^ d := by
  simp [PoleLabel]

def PoleRelation (l μ : Fin (d + 1) → ℝ) (t : ℝ) : Prop :=
  ((∀ i, t ≠ l i) ∧ ∑ i, μ i / (t - l i) = 0) ∨
    ∃ i, t = l i ∧ μ i = 0

theorem pole_axis_bound (l μ : Fin (d + 1) → ℝ) {m : Fin (d + 1)}
    {τ t C : ℝ} (hτ : τ ≤ 1 / 4) (ht : |t - l m| ≤ τ)
    (hgap : ∀ i, i ≠ m → 1 ≤ |l m - l i|)
    (hμ : ∑ i, |μ i| ≤ C) (hrel : PoleRelation l μ t) :
    |μ m| ≤ τ * (C / (1 - τ)) := by
  have hτ₀ : 0 ≤ τ := (abs_nonneg _).trans ht
  have hden : 0 < 1 - τ := by linarith
  have hc : 0 ≤ C := (Finset.sum_nonneg fun i _ => abs_nonneg (μ i)).trans hμ
  have hsep (i : Fin (d + 1)) (hi : i ≠ m) : 1 - τ ≤ |t - l i| := by
    have h := abs_add_le (l m - t) (t - l i)
    rw [show l m - t + (t - l i) = l m - l i by ring, abs_sub_comm (l m) t] at h
    linarith [hgap i hi]
  rcases hrel with ⟨hn, hs⟩ | ⟨i, hi, hzero⟩
  · rw [Fin.sum_univ_succAbove _ m] at hs hμ
    have hμr : ∑ j : Fin d, |μ (m.succAbove j)| ≤ C := by linarith [abs_nonneg (μ m)]
    have hquot : |μ m / (t - l m)| ≤ C / (1 - τ) := by
      rw [show μ m / (t - l m) =
        -(∑ j : Fin d, μ (m.succAbove j) / (t - l (m.succAbove j))) by linarith, abs_neg]
      calc
        _ ≤ ∑ j : Fin d, |μ (m.succAbove j) / (t - l (m.succAbove j))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin d, |μ (m.succAbove j)| / (1 - τ) := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_div]
          exact div_le_div_of_nonneg_left (abs_nonneg _) hden (hsep _ (m.succAbove_ne j))
        _ ≤ _ := by
          rw [← Finset.sum_div]
          exact div_le_div_of_nonneg_right hμr hden.le
    have hx := mul_le_mul hquot ht (abs_nonneg _) (div_nonneg hc hden.le)
    rw [← abs_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr (hn m))] at hx
    simpa only [mul_comm τ] using hx
  · have him : i = m := by
      by_contra hne
      have h := hsep i hne
      rw [hi, sub_self, abs_zero] at h
      linarith
    subst i
    rw [hzero, abs_zero]
    positivity

def poleCoupling (l : Fin (d + 1) → ℝ) (m i : Fin (d + 1)) (z : ℝ) : ℝ :=
  -(l m - l i) * z

def poleNativeSum {T : ℕ} [Fact (0 < (T : ℝ))] (l : Fin (d + 1) → ℝ)
    (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V (T : ℝ)) (q : PoleLabel d T) (z : ℝ) : ℝ :=
  ∑ j : Fin d, Hill.physicalBandLevel (q.2 j) (poleCoupling l q.1 (q.1.succAbove j) z • V)
    (Hill.scaledPotential_periodic V hV (poleCoupling l q.1 (q.1.succAbove j) z)) 0

theorem poleNativeSum_bound {T : ℕ} [Fact (0 < (T : ℝ))] (l : Fin (d + 1) → ℝ)
    (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V (T : ℝ)) {v D : ℝ}
    (hv : ∀ x, |V x| ≤ v) (hD : ∀ m i, |l m - l i| ≤ D)
    (q : PoleLabel d T) (z z' : ℝ) :
    |poleNativeSum l V hV q z - poleNativeSum l V hV q z'| ≤
      ((d : ℝ) * D * v) * |z - z'| := by
  have hv₀ : 0 ≤ v := (abs_nonneg _).trans (hv 0)
  unfold poleNativeSum
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, D * |z - z'| * v := by
      apply Finset.sum_le_sum
      intro j _
      let i := q.1.succAbove j
      refine (Hill.physicalBandLevel_scaled_abs_sub_le (q.2 j) V hV 0
        (poleCoupling l q.1 i z') (poleCoupling l q.1 i z) hv).trans ?_
      rw [show poleCoupling l q.1 i z - poleCoupling l q.1 i z' =
        -(l q.1 - l i) * (z - z') by unfold poleCoupling; ring, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hD _ _) (abs_nonneg _)) hv₀
    _ = _ := by simp; ring

/-- Native band choice by period unfolding and clipped-band comparison. -/
theorem native_pole_level {T N : ℕ} {P : ℝ} (hT : 0 < T) [Fact (0 < (T : ℝ))]
    (hP : 0 < P) (hN : 0 < N) (hPT : P = (N : ℝ) * (T : ℝ))
    (V W : ℝ →ᵇ ℝ) (hV : Function.Periodic V (T : ℝ)) (hW : Function.Periodic W P)
    {c c' E δ w : ℝ} (hVbound : ∀ x, |(c • V : ℝ →ᵇ ℝ) x| ≤ 4 * (1 / 100 : ℝ))
    (hδ : ∀ x, |(c • V : ℝ →ᵇ ℝ) x - (c' • W : ℝ →ᵇ ℝ) x| ≤ δ)
    (hmargin : |E| + δ + w < 3) (hw : 0 ≤ w)
    (hroot : |Hill.energyDiscriminant (c' • W : ℝ →ᵇ ℝ).continuous hP
      (Hill.scaledPotential_periodic W hW c') E| ≤ 2)
    (hwidth : ∀ θ ∈ Icc 0 Real.pi, ∀ j : ℕ,
      |Hill.clipEnergy 3 (Hill.physicalBandLevel j (c • V)
        (Hill.scaledPotential_periodic V hV c) (θ / (T : ℝ))) -
       Hill.clipEnergy 3 (Hill.physicalBandLevel j (c • V)
        (Hill.scaledPotential_periodic V hV c) 0)| ≤ w) :
    ∃ j : Fin (T + 3), |E - Hill.physicalBandLevel j (c • V)
      (Hill.scaledPotential_periodic V hV c) 0| ≤ δ + w := by
  have hT' : (0 : ℝ) < T := Fact.out
  obtain ⟨F, hF, hFroot⟩ := Hill.exists_native_discriminant_near_of_superperiod_bound
    hT' hP hN hPT (c • V) (c' • W) (Hill.scaledPotential_periodic V hV c)
      (Hill.scaledPotential_periodic W hW c') hδ hroot
  have hFabs : |F| ≤ δ + |E| := by
    have h := abs_add_le (F - E) E
    rw [sub_add_cancel] at h
    linarith
  have hFle : F ≤ 3 := by linarith [le_abs_self F]
  obtain ⟨θ, hθ, j, hj⟩ := Hill.exists_native_low_band_index hT (c • V)
    (Hill.scaledPotential_periodic V hV c) (by norm_num) hVbound hFle hFroot
  have hc := hwidth θ hθ j
  rw [hj] at hc
  have hd := Hill.abs_sub_le_of_clipEnergy (by norm_num : (0 : ℝ) ≤ 3) le_rfl
    (show |F| + w < 3 by linarith) hc
  refine ⟨j, ?_⟩
  have h := abs_add_le (E - F) (F - Hill.physicalBandLevel j (c • V)
      (Hill.scaledPotential_periodic V hV c) 0)
  rw [sub_add_sub_cancel, abs_sub_comm E F] at h
  linarith

/-- A single label's residual implies a bound on any two energies carrying that label. -/
theorem pole_reference_diameter {S : ℝ → ℝ} {a e z z' : ℝ}
    (ha : a < 1) (hS : |S z - S z'| ≤ a * |z - z'|)
    (hz : |z - S z| ≤ e) (hz' : |z' - S z'| ≤ e) :
    |z - z'| ≤ 2 * e / (1 - a) := by
  have h₁ := abs_add_le (z - S z) (S z - S z')
  have h₂ := abs_add_le ((z - S z) + (S z - S z')) (S z' - z')
  rw [show (z - S z) + (S z - S z') + (S z' - z') = z - z' by ring,
    abs_sub_comm (S z') z'] at h₂
  apply (le_div_iff₀ (sub_pos.mpr ha)).2
  nlinarith only [h₁, h₂, hS, hz, hz']

/-- Convert the thin grating's branch statement to ordered native levels. -/
theorem pole_width_of_grating {T : ℕ} (hT : 0 < T) [Fact (0 < (T : ℝ))]
    (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V (T : ℝ)) {D w c : ℝ}
    (hwidth : Hill.ClippedBandWidths V hT hV 1 (2 * D) 5 w)
    (hc₁ : 1 ≤ |c|) (hc₂ : |c| ≤ 2 * D) (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) (j : ℕ) :
    |Hill.clipEnergy 3 (Hill.physicalBandLevel j (c • V)
      (Hill.scaledPotential_periodic V hV c) (θ / (T : ℝ))) -
     Hill.clipEnergy 3 (Hill.physicalBandLevel j (c • V)
      (Hill.scaledPotential_periodic V hV c) 0)| ≤ w := by
  have hwidth₃ := hwidth.smaller_window (r := 3) (by norm_num) (by norm_num)
  let U := c • V
  let hU := Hill.scaledPotential_periodic V hV c
  let E := Hill.physicalBandPhase j U hU
  obtain ⟨K, hK⟩ := Hill.physicalBandPhase_lipschitz j U hU
  have hT' : (0 : ℝ) < (T : ℝ) := Fact.out
  have hbranch (s : ℝ) (_ : s ∈ Icc (-Real.pi) Real.pi) :
      Hill.couplingDiscriminant V V.continuous hT' hV (c, E s) = 2 * Real.cos s :=
    Hill.physicalBandPhase_discriminant j U hU s
  have hzero : (0 : ℝ) ∈ Icc (-Real.pi) Real.pi :=
    ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩
  have hθ' : θ ∈ Icc (-Real.pi) Real.pi := ⟨hzero.1.trans hθ.1, hθ.2⟩
  simpa only [E, Hill.physicalBandPhase, zero_div] using
    hwidth₃ c hc₁ hc₂ E K hK hbranch 0 hzero θ hθ'

/-- Near a pole, the separated levels assign the energy to an actual native reference. -/
theorem pole_reference_of_levels {T N : ℕ} {P : ℝ} (hT : 0 < T) [Fact (0 < (T : ℝ))]
    (hP : 0 < P) (hN : 0 < N) (hPT : P = (N : ℝ) * (T : ℝ))
    (V W : ℝ →ᵇ ℝ) (hV : Function.Periodic V (T : ℝ)) (hW : Function.Periodic W P)
    (l μ : Fin (d + 1) → ℝ) (m : Fin (d + 1)) {D v τ ζ w z t : ℝ}
    (hD : ∀ i, |l m - l i| ≤ D) (hsmall : 2 * D * v ≤ 4 * (1 / 100 : ℝ))
    (hgap : ∀ i, i ≠ m → 1 ≤ |l m - l i|)
    (hVbound : ∀ x, |V x| ≤ v) (hWbound : ∀ x, |W x| ≤ v)
    (hclose : ∀ x, |W x - V x| ≤ ζ) (hw : 0 ≤ w)
    (hwidth : Hill.ClippedBandWidths V hT hV 1 (2 * D) 5 w)
    (hz : z ∈ Icc (1 : ℝ) 2) (hτ : τ ≤ 1 / 4) (ht : |t - l m| ≤ τ)
    (hμ : ∑ i, |μ i| ≤ 9 / 4) (hsum : ∑ i, μ i = z)
    (hmargin : ∀ i, |μ i| + (2 * v * τ + 2 * D * ζ) + w < 3)
    (hrel : PoleRelation l μ t)
    (hroot : ∀ i, |Hill.energyDiscriminant
      ((-(t - l i) * z) • W : ℝ →ᵇ ℝ).continuous hP
      (Hill.scaledPotential_periodic W hW (-(t - l i) * z)) (μ i)| ≤ 2) :
    ∃ q : PoleLabel d T, q.1 = m ∧
      |z - poleNativeSum l V hV q z| ≤
        3 * τ + (d : ℝ) * (2 * v * τ + 2 * D * ζ + w) := by
  classical
  have hv : 0 ≤ v := (abs_nonneg _).trans (hVbound 0)
  have hζ : 0 ≤ ζ := (abs_nonneg _).trans (hclose 0)
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD m)
  have hzz : |z| ≤ 2 := by rw [abs_of_nonneg (zero_le_one.trans hz.1)]; exact hz.2
  have hτ₀ := (abs_nonneg _).trans ht
  have haxis := pole_axis_bound l μ hτ ht hgap hμ hrel
  have haxis₃ : |μ m| ≤ 3 * τ := by
    refine haxis.trans ?_
    rw [mul_comm (3 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ hτ₀
    apply (div_le_iff₀ (show 0 < 1 - τ by linarith)).2
    linarith
  have hchoice (j : Fin d) : ∃ k : Fin (T + 3),
      |μ (m.succAbove j) - Hill.physicalBandLevel k
        (poleCoupling l m (m.succAbove j) z • V)
        (Hill.scaledPotential_periodic V hV (poleCoupling l m (m.succAbove j) z)) 0| ≤
        2 * v * τ + 2 * D * ζ + w := by
    let i := m.succAbove j
    let c := poleCoupling l m i z
    let c' := -(t - l i) * z
    have hcabs : |c| = |l m - l i| * |z| := by simp only [c, poleCoupling, abs_mul, abs_neg]
    have hc₁ : 1 ≤ |c| := by
      rw [hcabs, abs_of_nonneg (zero_le_one.trans hz.1)]
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ _ := mul_le_mul (hgap i (m.succAbove_ne j)) hz.1 (by norm_num) (abs_nonneg _)
    have hc₂ : |c| ≤ 2 * D := by
      rw [hcabs, mul_comm (2 : ℝ)]
      exact mul_le_mul (hD i) hzz (abs_nonneg _) hD₀
    have hδ (x : ℝ) : |(c • V : ℝ →ᵇ ℝ) x - (c' • W : ℝ →ᵇ ℝ) x| ≤
        2 * v * τ + 2 * D * ζ := by
      change |c * V x - c' * W x| ≤ _
      rw [abs_sub_comm]
      rw [show c' * W x - c * V x =
        (-z) * (t - l m) * W x + (-z) * (l m - l i) * (W x - V x) by
          unfold c c' poleCoupling
          ring]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_neg]
      have h₁ := mul_le_mul (mul_le_mul hzz ht (abs_nonneg _) (by norm_num))
        (hWbound x) (abs_nonneg _) (mul_nonneg (by norm_num) hτ₀)
      have h₂ := mul_le_mul hc₂ (hclose x) (abs_nonneg _)
        (mul_nonneg (by norm_num) hD₀)
      rw [hcabs, mul_comm |l m - l i|] at h₂
      nlinarith only [h₁, h₂]
    apply native_pole_level hT hP hN hPT V W hV hW (c := c) (c' := c')
      (fun x => ?_) hδ (hmargin i) hw (hroot i)
      (pole_width_of_grating hT V hV hwidth hc₁ hc₂)
    change |c * V x| ≤ _
    rw [abs_mul]
    exact (mul_le_mul hc₂ (hVbound x) (abs_nonneg _) (mul_nonneg (by norm_num) hD₀)).trans hsmall
  choose k hk using hchoice
  refine ⟨(m, k), rfl, ?_⟩
  rw [Fin.sum_univ_succAbove _ m] at hsum
  unfold poleNativeSum
  have heq : z - (∑ j : Fin d, Hill.physicalBandLevel (k j)
        (poleCoupling l m (m.succAbove j) z • V)
        (Hill.scaledPotential_periodic V hV (poleCoupling l m (m.succAbove j) z)) 0) =
      μ m + ∑ j : Fin d, (μ (m.succAbove j) - Hill.physicalBandLevel (k j)
        (poleCoupling l m (m.succAbove j) z • V)
        (Hill.scaledPotential_periodic V hV (poleCoupling l m (m.succAbove j) z)) 0) := by
    rw [Finset.sum_sub_distrib, ← hsum]
    ring
  change |z - (∑ j : Fin d, _)| ≤ _
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add haxis₃ ?_)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j _ => hk j).trans_eq (by simp; ring))

/-- A label's residual set is covered by a closed interval of the claimed diameter. -/
theorem pole_native_closed_cover {T : ℕ} [Fact (0 < (T : ℝ))]
    (l : Fin (d + 1) → ℝ) (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V (T : ℝ))
    {v D e : ℝ} (hev : 0 ≤ e) (ha : (d : ℝ) * D * v < 1)
    (hv : ∀ x, |V x| ≤ v) (hD : ∀ m i, |l m - l i| ≤ D) :
    ∃ (left right : PoleLabel d T → ℝ),
      (∀ q, left q ≤ right q) ∧
      (∀ q z, |z - poleNativeSum l V hV q z| ≤ e → z ∈ Icc (left q) (right q)) ∧
      (∑ q, (right q - left q)) ≤
        (((d + 1) * (T + 3) ^ d : ℕ) : ℝ) * (2 * e / (1 - (d : ℝ) * D * v)) := by
  classical
  let width := 2 * e / (1 - (d : ℝ) * D * v)
  have hw : 0 ≤ width := div_nonneg (mul_nonneg (by norm_num) hev) (sub_nonneg.mpr ha.le)
  have hcover (q : PoleLabel d T) := Maxwell.compact_interval_for_band
    (s := {z : ℝ | |z - poleNativeSum l V hV q z| ≤ e}) hw
    (fun z hz z' hz' => pole_reference_diameter ha (poleNativeSum_bound l V hV hv hD q z z') hz hz')
  choose left right horder hlength hsub using hcover
  refine ⟨left, right, horder, fun q _ hz => hsub q hz, ?_⟩
  calc
    _ ≤ ∑ _q : PoleLabel d T, width := Finset.sum_le_sum fun q _ => hlength q
    _ = _ := by simp [width, nsmul_eq_mul]


/-- The kinetic lower bound and the energy sum give both pole energy budgets. -/
theorem pole_level_energy_bounds {P : ℝ} (hP : 0 < P)
    (W : ℝ →ᵇ ℝ) (hW : Function.Periodic W P)
    (l μ : Fin (d + 1) → ℝ) {v D t z : ℝ}
    (hWbound : ∀ x, |W x| ≤ v) (hD : 0 ≤ D)
    (ht : ∀ i, |t - l i| ≤ D) (hz : z ∈ Icc (1 : ℝ) 2)
    (hsum : ∑ i, μ i = z)
    (hroot : ∀ i, |Hill.energyDiscriminant
      ((-(t - l i) * z) • W : ℝ →ᵇ ℝ).continuous hP
      (Hill.scaledPotential_periodic W hW (-(t - l i) * z)) (μ i)| ≤ 2) :
    (∀ i, |μ i| ≤ 2 + (d : ℝ) * (2 * D * v) + (2 * D * v)) ∧
      ∑ i, |μ i| ≤ 2 + ((d + 1 : ℕ) : ℝ) * (2 * (2 * D * v)) := by
  have hv := (abs_nonneg _).trans (hWbound 0)
  have hzz : |z| ≤ 2 := by rw [abs_of_nonneg (zero_le_one.trans hz.1)]; exact hz.2
  let M := 2 * D * v
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hlow (i : Fin (d + 1)) : -M ≤ μ i := by
    let c := -(t - l i) * z
    let U : ℝ →ᵇ ℝ := c • W
    let hU := Hill.scaledPotential_periodic W hW c
    have hpot (x : ℝ) : |U x| ≤ M := by
      change |c * W x| ≤ M
      rw [abs_mul, show |c| = |t - l i| * |z| by simp only [c, abs_mul, abs_neg]]
      unfold M
      have hscale := mul_le_mul (ht i) hzz (abs_nonneg _) hD
      rw [mul_comm D] at hscale
      exact mul_le_mul hscale (hWbound x) (abs_nonneg _) (by positivity)
    obtain ⟨θ, hθ⟩ := (Hill.abs_le_two_iff_exists_cos _).mp (hroot i)
    refine Hill.energy_lower_of_discriminant hP (θ / P) U hU hpot ?_
    rw [show P * (θ / P) = θ by field_simp]
    exact hθ
  constructor
  · intro i
    have h := hsum
    rw [Fin.sum_univ_succAbove _ i] at h
    have hother : -(d : ℝ) * M ≤ ∑ j : Fin d, μ (i.succAbove j) := by
      simpa [nsmul_eq_mul, mul_neg, neg_mul] using
        (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d)))
          fun j _ => hlow (i.succAbove j))
    exact abs_le.mpr ⟨by nlinarith [hlow i, mul_nonneg (Nat.cast_nonneg d : 0 ≤ (d : ℝ)) hM],
      by linarith [hz.2]⟩
  · calc
      _ ≤ ∑ i, (μ i + 2 * M) := by
        apply Finset.sum_le_sum
        intro i _
        exact abs_le.mpr ⟨by linarith [hlow i], by linarith⟩
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, hsum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change z + ((d + 1 : ℕ) : ℝ) * (2 * M) ≤
          2 + ((d + 1 : ℕ) : ℝ) * (2 * M)
        linarith only [hz.2]


/-- Root data at positive energies in the closed pole neighborhoods are covered by
(n(T+3)^{n-1}) closed intervals. The proof uses the native periodic references. -/
theorem pole_cover_of_hill_admission {T N : ℕ} {P : ℝ} (hT : 0 < T)
    [Fact (0 < (T : ℝ))] (hP : 0 < P) (hN : 0 < N)
    (hPT : P = (N : ℝ) * (T : ℝ))
    (V W : ℝ →ᵇ ℝ) (hV : Function.Periodic V (T : ℝ)) (hW : Function.Periodic W P)
    (l : Fin (d + 1) → ℝ) {D v τ ζ w e : ℝ} (hD : ∀ m i, |l m - l i| ≤ D)
    (hgap : ∀ m i, i ≠ m → 1 ≤ |l m - l i|)
    (hVbound : ∀ x, |V x| ≤ v) (hWbound : ∀ x, |W x| ≤ v)
    (hclose : ∀ x, |W x - V x| ≤ ζ) (hw : 0 ≤ w)
    (hwidth : Hill.ClippedBandWidths V hT hV 1 (2 * D) 5 w)
    (hτ₀ : 0 ≤ τ) (hτ : τ ≤ 1 / 4)
    (hsmall : 2 * D * v ≤ 4 * (1 / 100 : ℝ))
    (hsumBudget : 2 + ((d + 1 : ℕ) : ℝ) * (2 * (2 * D * v)) ≤ 9 / 4)
    (hmargin : 2 + (d : ℝ) * (2 * D * v) + (2 * D * v) +
      (2 * v * τ + 2 * D * ζ) + w < 3)
    (hLip : (d : ℝ) * D * v < 1)
    (he : 3 * τ + (d : ℝ) * (2 * v * τ + 2 * D * ζ + w) ≤ e) :
    ∃ (left right : PoleLabel d T → ℝ),
      (∀ q, left q ≤ right q) ∧
      (∑ q, (right q - left q)) ≤
        (((d + 1) * (T + 3) ^ d : ℕ) : ℝ) * (2 * e / (1 - (d : ℝ) * D * v)) ∧
      ∀ (m : Fin (d + 1)) (μ : Fin (d + 1) → ℝ) (z t : ℝ), z ∈ Icc 1 2 →
        (∀ i, |t - l i| ≤ D) → |t - l m| ≤ τ → (∑ i, μ i) = z → PoleRelation l μ t →
        (∀ i, |Hill.energyDiscriminant
          ((-(t - l i) * z) • W : ℝ →ᵇ ℝ).continuous hP
          (Hill.scaledPotential_periodic W hW (-(t - l i) * z)) (μ i)| ≤ 2) →
        ∃ q : PoleLabel d T, q.1 = m ∧ z ∈ Icc (left q) (right q) := by
  have hD₀ := (abs_nonneg _).trans (hD 0 0)
  have hv := (abs_nonneg _).trans (hVbound 0)
  have hζ := (abs_nonneg _).trans (hclose 0)
  have he₀ : 0 ≤ e := le_trans (by positivity) he
  obtain ⟨left, right, horder, hsub, hlen⟩ :=
    pole_native_closed_cover l V hV he₀ hLip hVbound hD
  refine ⟨left, right, horder, hlen, ?_⟩
  intro m μ z t hz ht hnear hsum hrel hroot
  obtain ⟨hlevel, habs⟩ := pole_level_energy_bounds hP W hW l μ hWbound hD₀ ht hz hsum hroot
  obtain ⟨q, hqm, hq⟩ := pole_reference_of_levels hT hP hN hPT V W hV hW l μ m
    (hD m) hsmall (hgap m) hVbound hWbound hclose hw hwidth hz hτ hnear (habs.trans hsumBudget)
    hsum (fun i => by linarith [hlevel i]) hrel hroot
  exact ⟨q, hqm, hsub q z (hq.trans he)⟩

end MaxwellND
