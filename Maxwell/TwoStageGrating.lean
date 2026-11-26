import Maxwell.ThinGrating
import Maxwell.BandBounds

/-! # The two smooth gratings used by the pole and regular covers -/

noncomputable section
namespace Maxwell.Hill

open Set
open scoped BoundedContinuousFunction ContDiff

/-- The two actual material profiles and the width budgets for Maxwell admission. -/
structure TwoStageGrating (v : ℝ) where
  V₁ : ℝ →ᵇ ℝ
  V₂ : ℝ →ᵇ ℝ
  P₁ : ℕ
  P₂ : ℕ
  P₁_pos : 0 < P₁
  P₂_pos : 0 < P₂
  period_divides : P₁ ∣ P₂
  V₁_smooth : ContDiff ℝ ∞ (V₁ : ℝ → ℝ)
  V₂_smooth : ContDiff ℝ ∞ (V₂ : ℝ → ℝ)
  V₁_periodic : Function.Periodic (V₁ : ℝ → ℝ) (P₁ : ℝ)
  V₂_periodic : Function.Periodic (V₂ : ℝ → ℝ) (P₂ : ℝ)
  V₁_bound : ∀ x, |V₁ x| ≤ v
  V₂_bound : ∀ x, |V₂ x| ≤ v
  τ : ℝ
  ζ : ℝ
  w₁ : ℝ
  w₂ : ℝ
  τ_def : τ = 1 / (8192 * (((P₁ + 3 : ℕ) : ℝ)) ^ 2)
  τ_pos : 0 < τ
  τ_le_quarter : τ ≤ 1 / 4
  ζ_def : ζ = min (v / 4) τ
  ζ_pos : 0 < ζ
  ζ_le_τ : ζ ≤ τ
  close : ∀ x, |V₁ x - V₂ x| ≤ ζ
  w₁_pos : 0 < w₁
  w₂_pos : 0 < w₂
  stage₁_budget : (((P₁ + 3 : ℕ) : ℝ)) ^ 2 * w₁ < 1 / 1024
  stage₂_budget : 2 * (((P₂ + 3 : ℕ) : ℝ)) ^ 3 * bandDStar v τ * w₂ < 1 / 16
  w₂_small : w₂ < 1 / 12
  clipping_margin : 2 + 8 * v + (2 * v * τ + 4 * ζ) + w₁ < 3
  width₁ : ClippedBandWidths V₁ P₁_pos V₁_periodic 1 4 5 w₁
  width₂ : ClippedBandWidths V₂ P₂_pos V₂_periodic τ 4 5 w₂

abbrev TwoStageGrating.b₁ {v : ℝ} (g : TwoStageGrating v) : ℕ := g.P₁ + 3
abbrev TwoStageGrating.b₂ {v : ℝ} (g : TwoStageGrating v) : ℕ := g.P₂ + 3

private theorem clipEnergy_nested {r R : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) (x : ℝ) :
    clipEnergy r (clipEnergy R x) = clipEnergy r x := by
  by_cases hlo : x ≤ -R
  · have hx : clipEnergy R x = -R := max_eq_left ((min_le_right _ _).trans hlo)
    have h₁ : clipEnergy r (-R) = -r :=
      max_eq_left ((min_le_right _ _).trans (neg_le_neg hR))
    have h₂ : clipEnergy r x = -r :=
      max_eq_left ((min_le_right _ _).trans (hlo.trans (neg_le_neg hR)))
    rw [hx, h₁, h₂]
  by_cases hhi : R ≤ x
  · have hx : clipEnergy R x = R := by
      rw [clipEnergy, min_eq_left hhi, max_eq_right (by linarith)]
    have h₁ : clipEnergy r R = r := by
      rw [clipEnergy, min_eq_left hR, max_eq_right (by linarith)]
    have h₂ : clipEnergy r x = r := by
      rw [clipEnergy, min_eq_left (hR.trans hhi), max_eq_right (by linarith)]
    rw [hx, h₁, h₂]
  · have hx : clipEnergy R x = x := by
      rw [clipEnergy, min_eq_right (le_of_lt (lt_of_not_ge hhi)),
        max_eq_right (le_of_lt (lt_of_not_ge hlo))]
    rw [hx]

/-- A bound on clipped widths survives further clipping to a smaller interval. -/
theorem ClippedBandWidths.smaller_window {V : ℝ →ᵇ ℝ} {P : ℕ} {hP : 0 < P}
    {hp : Function.Periodic (V : ℝ → ℝ) (P : ℝ)} {c₀ C R r w : ℝ}
    (h : ClippedBandWidths V hP hp c₀ C R w) (hr : 0 ≤ r) (hR : r ≤ R) :
    ClippedBandWidths V hP hp c₀ C r w := by
  intro c hc hC E K hlip hΔ a ha b hb
  have hd := (clipEnergy_lipschitz r).dist_le_mul (clipEnergy R (E b)) (clipEnergy R (E a))
  have he : |clipEnergy r (E b) - clipEnergy r (E a)| ≤
      |clipEnergy R (E b) - clipEnergy R (E a)| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, clipEnergy_nested hr hR] using hd
  exact he.trans (h c hc hC E K hlip hΔ a ha b hb)

private theorem abs_sub_le_dist {f g : ℝ →ᵇ ℝ} (x : ℝ) : |f x - g x| ≤ dist f g := by
  rw [← Real.dist_eq]
  exact BoundedContinuousFunction.dist_coe_le_dist x

/-- The first profile has pole-width budget at fixed nonzero coupling. The
second uses the first period to set the pole threshold and has the regular-width
budget over all remaining couplings. -/
theorem exists_twoStageGrating {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1 / 100) :
    Nonempty (TwoStageGrating v) := by
  let Z : ℝ →ᵇ ℝ := BoundedContinuousFunction.const ℝ 0
  obtain ⟨P₁, hP₁, V₁, hp₁, w₁, _, hs₁, hd₁, hw₁, hb₁', hwidth₁⟩ :=
    exists_thin_grating 1 Nat.one_pos Z contDiff_const (fun _ => rfl)
      (C := 4) (R := 5) (ε := v / 2) (wstar := 1 / 1024)
      zero_lt_one (by norm_num) (half_pos hv) (by norm_num) 2
  let b₁ : ℝ := ((P₁ + 3 : ℕ) : ℝ)
  have hb₁ : 1 ≤ b₁ := by dsimp [b₁]; exact_mod_cast (show 1 ≤ P₁ + 3 by omega)
  have hbudget₁ : b₁ ^ 2 * w₁ < 1 / 1024 := by simpa [b₁] using hb₁'
  have hpow₁ : 1 ≤ b₁ ^ 2 := one_le_pow₀ hb₁
  have hw₁small : w₁ < 1 / 1024 :=
    (le_mul_of_one_le_left hw₁.le hpow₁).trans_lt hbudget₁
  have hV₁ (x : ℝ) : |V₁ x| ≤ v / 4 := by
    have hx := (abs_sub_le_dist (f := V₁) (g := Z) x).trans hd₁
    change |V₁ x - 0| ≤ v / 2 / 2 at hx
    rw [sub_zero] at hx
    linarith
  let τ := 1 / (8192 * b₁ ^ 2)
  let ζ := min (v / 4) τ
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτq : τ ≤ 1 / 4 := by
    dsimp [τ]
    apply (div_le_iff₀ (by positivity : 0 < 8192 * b₁ ^ 2)).mpr
    linarith only [hpow₁]
  have hζ : 0 < ζ := lt_min (by positivity) hτ
  have hζτ : ζ ≤ τ := min_le_right _ _
  have hζv : ζ ≤ v / 4 := min_le_left _ _
  let D := bandDStar v τ
  have hD : 0 < D := bandDStar_pos hv.le hv' hτ
  let δ := min (1 / 12) (1 / (32 * D))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨P₂, hP₂, V₂, hp₂, w₂, hdiv, hs₂, hd₂, hw₂, hb₂', hwidth₂⟩ :=
    exists_thin_grating P₁ hP₁ V₁ hs₁ hp₁ (C := 4) (R := 5) (ε := 2 * ζ) (wstar := δ)
      hτ (by norm_num) (by positivity) hδ 3
  let b₂ : ℝ := ((P₂ + 3 : ℕ) : ℝ)
  have hb₂ : 1 ≤ b₂ := by dsimp [b₂]; exact_mod_cast (show 1 ≤ P₂ + 3 by omega)
  have hbudget₂' : b₂ ^ 3 * w₂ < δ := by simpa [b₂] using hb₂'
  have hbudget₂ : 2 * b₂ ^ 3 * D * w₂ < 1 / 16 := by
    calc
      _ = (2 * D) * (b₂ ^ 3 * w₂) := by ring
      _ < (2 * D) * (1 / (32 * D)) :=
        mul_lt_mul_of_pos_left (hbudget₂'.trans_le (min_le_right _ _)) (by positivity)
      _ = 1 / 16 := by field_simp; norm_num
  have hw₂small : w₂ < 1 / 12 :=
    ((le_mul_of_one_le_left hw₂.le (one_le_pow₀ hb₂)).trans_lt hbudget₂').trans_le
      (min_le_left _ _)
  have hclose (x : ℝ) : |V₂ x - V₁ x| ≤ ζ := by
    have hx := (abs_sub_le_dist (f := V₂) (g := V₁) x).trans hd₂
    linarith
  have hV₂ (x : ℝ) : |V₂ x| ≤ v := by
    calc
      _ = |(V₂ x - V₁ x) + V₁ x| := by rw [sub_add_cancel]
      _ ≤ |V₂ x - V₁ x| + |V₁ x| := abs_add_le _ _
      _ ≤ v := by linarith [hclose x, hV₁ x]
  have hclip : 2 + 8 * v + (2 * v * τ + 4 * ζ) + w₁ < 3 := by
    have hh := mul_le_mul_of_nonneg_left hτq (show 0 ≤ 2 * v by positivity)
    linarith only [hv', hζv, hw₁small, hh]
  exact ⟨{
    V₁ := V₁
    V₂ := V₂
    P₁ := P₁
    P₂ := P₂
    P₁_pos := hP₁
    P₂_pos := hP₂
    period_divides := hdiv
    V₁_smooth := hs₁
    V₂_smooth := hs₂
    V₁_periodic := hp₁
    V₂_periodic := hp₂
    V₁_bound := fun x => (hV₁ x).trans (by linarith)
    V₂_bound := hV₂
    τ := τ
    ζ := ζ
    w₁ := w₁
    w₂ := w₂
    τ_def := rfl
    τ_pos := hτ
    τ_le_quarter := hτq
    ζ_def := rfl
    ζ_pos := hζ
    ζ_le_τ := hζτ
    close := fun x => (abs_sub_comm _ _).trans_le (hclose x)
    w₁_pos := hw₁
    w₂_pos := hw₂
    stage₁_budget := hbudget₁
    stage₂_budget := hbudget₂
    w₂_small := hw₂small
    clipping_margin := hclip
    width₁ := hwidth₁
    width₂ := hwidth₂
  }⟩

end Maxwell.Hill
