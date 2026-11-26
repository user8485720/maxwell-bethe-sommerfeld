import Maxwell.BandBounds
import Maxwell.Separation

/-! # Admitted regular Hill chambers

At fixed ordered indices, the three axial reference levels give a reference
sum and a secular function. An admitted point anchors the reference sum across
its chamber, making the secular change strictly signed even at level crossings.
-/

noncomputable section

namespace Maxwell

open Set Separation

/-- The two closed parts of the principal-axis chambers, trimmed by the
required distance from the poles `-1`, `0`, and `1`. -/
def regularChamber (τ : ℝ) (c : Fin 2) : Set ℝ :=
  if c = 0 then Icc (-1 + τ) (-τ) else Icc τ (1 - τ)

/-- The denominator for axis `i` in the regular secular equation. -/
def principalDenominator (t : ℝ) (i : Fin 3) : ℝ := t - principalAxes i

@[simp] theorem principalDenominator_zero (t : ℝ) : principalDenominator t 0 = t + 1 := by
  change t - (-1) = t + 1
  ring

@[simp] theorem principalDenominator_one (t : ℝ) : principalDenominator t 1 = t := by
  change t - 0 = t
  ring

@[simp] theorem principalDenominator_two (t : ℝ) : principalDenominator t 2 = t - 1 := rfl

theorem regularChamber_mem_Icc {τ t : ℝ} (hτ : 0 ≤ τ) {c : Fin 2}
    (ht : t ∈ regularChamber τ c) : t ∈ Icc (-1 : ℝ) 1 := by
  fin_cases c <;> simp [regularChamber] at ht
  all_goals exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem regularChamber_denom_lower {τ t : ℝ} (hτ : 0 ≤ τ) {c : Fin 2}
    (ht : t ∈ regularChamber τ c) (i : Fin 3) : τ ≤ |principalDenominator t i| := by
  have ht' := regularChamber_mem_Icc hτ ht
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  have hleft : 0 ≤ t + 1 := by linarith [ht'.1]
  have hright : t - 1 ≤ 0 := by linarith [ht'.2]
  fin_cases c
  · have h : -1 + τ ≤ t ∧ t ≤ -τ := by simpa [regularChamber] using ht
    have hneg : t ≤ 0 := by linarith [h.2]
    rcases hi with rfl | rfl | rfl <;> simp only [principalDenominator_zero, principalDenominator_one,
      principalDenominator_two, abs_of_nonneg hleft, abs_of_nonpos hright, abs_of_nonpos hneg]
    all_goals linarith [h.1, h.2]
  · have h : τ ≤ t ∧ t ≤ 1 - τ := by simpa [regularChamber] using ht
    have hpos : 0 ≤ t := hτ.trans h.1
    rcases hi with rfl | rfl | rfl <;> simp only [principalDenominator_zero, principalDenominator_one,
      principalDenominator_two, abs_of_nonneg hleft, abs_of_nonpos hright, abs_of_nonneg hpos]
    all_goals linarith [h.1, h.2]

theorem principalDenominator_abs_le_two {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (i : Fin 3) : |principalDenominator t i| ≤ 2 := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  apply abs_le.mpr
  rcases hi with rfl | rfl | rfl <;> simp only [principalDenominator_zero, principalDenominator_one,
    principalDenominator_two] <;> constructor <;> linarith [ht.1, ht.2]

theorem principalDenominator_sum_abs_le_three {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (∑ i, |principalDenominator t i|) ≤ 3 := by
  have ht' : |t| ≤ 1 := abs_le.mpr (by simpa using ht)
  rw [Fin.sum_univ_three, principalDenominator_zero, principalDenominator_one,
    principalDenominator_two, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t+1),
    abs_of_nonpos (by linarith [ht.2] : t-1 ≤ 0)]
  linarith

theorem regularChamber_dist_le_one {τ t u : ℝ} (hτ : 0 ≤ τ) {c : Fin 2}
    (ht : t ∈ regularChamber τ c) (hu : u ∈ regularChamber τ c) : |t - u| ≤ 1 := by
  apply abs_le.mpr
  fin_cases c
  · have h₁ : -1 + τ ≤ t ∧ t ≤ -τ := by simpa [regularChamber] using ht
    have h₂ : -1 + τ ≤ u ∧ u ≤ -τ := by simpa [regularChamber] using hu
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  · have h₁ : τ ≤ t ∧ t ≤ 1 - τ := by simpa [regularChamber] using ht
    have h₂ : τ ≤ u ∧ u ≤ 1 - τ := by simpa [regularChamber] using hu
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem regularChamber_denom_mul_pos {τ t u : ℝ} (hτ : 0 < τ) {c : Fin 2}
    (ht : t ∈ regularChamber τ c) (hu : u ∈ regularChamber τ c) (i : Fin 3) :
    0 < principalDenominator t i * principalDenominator u i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  fin_cases c
  · have h₁ : -1 + τ ≤ t ∧ t ≤ -τ := by simpa [regularChamber] using ht
    have h₂ : -1 + τ ≤ u ∧ u ≤ -τ := by simpa [regularChamber] using hu
    rcases hi with rfl | rfl | rfl <;> simp only [principalDenominator_zero, principalDenominator_one,
      principalDenominator_two]
    · exact mul_pos (by linarith [h₁.1]) (by linarith [h₂.1])
    · exact mul_pos_of_neg_of_neg (by linarith [h₁.2]) (by linarith [h₂.2])
    · exact mul_pos_of_neg_of_neg (by linarith [h₁.2]) (by linarith [h₂.2])
  · have h₁ : τ ≤ t ∧ t ≤ 1 - τ := by simpa [regularChamber] using ht
    have h₂ : τ ≤ u ∧ u ≤ 1 - τ := by simpa [regularChamber] using hu
    rcases hi with rfl | rfl | rfl <;> simp only [principalDenominator_zero, principalDenominator_one,
      principalDenominator_two]
    · exact mul_pos (by linarith [h₁.1]) (by linarith [h₂.1])
    · exact mul_pos (hτ.trans_le h₁.1) (hτ.trans_le h₂.1)
    · exact mul_pos_of_neg_of_neg (by linarith [h₁.2]) (by linarith [h₂.2])

/-- A parameter in the principal interval whose denominators avoid the poles
belongs to one of the two regular chambers. -/
theorem exists_mem_regularChamber {τ t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (haway : ∀ i, τ ≤ |principalDenominator t i|) :
    ∃ c : Fin 2, t ∈ regularChamber τ c := by
  have hl := haway 0
  have hm := haway 1
  have hr := haway 2
  rw [principalDenominator_zero, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t+1)] at hl
  rw [principalDenominator_two, abs_of_nonpos (by linarith [ht.2] : t-1 ≤ 0)] at hr
  rw [principalDenominator_one] at hm
  rcases le_total t 0 with hn | hp
  · rw [abs_of_nonpos hn] at hm
    exact ⟨0, by simpa [regularChamber] using
      (show -1 + τ ≤ t ∧ t ≤ -τ from ⟨by linarith, by linarith⟩)⟩
  · rw [abs_of_nonneg hp] at hm
    exact ⟨1, by simpa [regularChamber] using
      (show τ ≤ t ∧ t ≤ 1 - τ from ⟨hm, by linarith⟩)⟩

/-- The spectral comparison laws for one fixed triple of axial reference indices. -/
structure RegularBandComparison (v : ℝ) (β : Fin 3 → ℝ → ℝ → ℝ) : Prop where
  parameterShift : ∀ i t u z, z ∈ Icc (1 : ℝ) 2 →
    |β i u z - β i t z| ≤ z * v * |u-t|
  energyShift : ∀ i t z z',
    |β i t z' - β i t z| ≤ |principalDenominator t i| * v * |z'-z|
  ratio : ∀ i t u z, t < u → z ∈ Icc (1 : ℝ) 2 →
    0 < principalDenominator t i * principalDenominator u i →
    β i u z / principalDenominator u i ≤ β i t z / principalDenominator t i

/-- Actual admitted parameter and energy pairs for the given reference triple. -/
def regularBandPoints (τ w : ℝ) (c : Fin 2) (β : Fin 3 → ℝ → ℝ → ℝ) :
    Set (ℝ × ℝ) :=
  {p | p.1 ∈ regularChamber τ c ∧ p.2 ∈ Icc 1 2 ∧
    ∃ μ : Fin 3 → ℝ, (∀ i, |μ i - β i p.1 p.2| ≤ w) ∧
      (∑ i, μ i) = p.2 ∧ (∑ i, μ i / principalDenominator p.1 i) = 0}

/-- For an empty admitted set there is no reference anchor, and the comparison
chamber in the estimate package is empty. -/
def regularFiber (τ w : ℝ) (c : Fin 2) (β : Fin 3 → ℝ → ℝ → ℝ) : RegularBandFiber where
  chamber := {t | t ∈ regularChamber τ c ∧ (regularBandPoints τ w c β).Nonempty}
  points := regularBandPoints τ w c β
  refSum := fun t z => ∑ i, β i t z
  secular := fun t z => ∑ i, β i t z / principalDenominator t i

private theorem abs_sub_sum_le_sum_abs {x y : Fin 3 → ℝ} :
    |(∑ i, x i) - (∑ i, y i)| ≤ ∑ i, |x i - y i| := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

private theorem regular_sum_shift {τ w v : ℝ} {c : Fin 2} {β : Fin 3 → ℝ → ℝ → ℝ}
    (hv : 0 ≤ v) (hτ : 0 ≤ τ) (hβ : RegularBandComparison v β)
    {t u z z' : ℝ} (hu : u ∈ regularChamber τ c) (hz : z ∈ Icc (1 : ℝ) 2) :
    |(regularFiber τ w c β).refSum t z - (regularFiber τ w c β).refSum u z'| ≤
      6*v*|t-u| + 3*v*|z-z'| := by
  let r := (regularFiber τ w c β).refSum
  have ht : |r t z - r u z| ≤ 6*v*|t-u| := by
    change |(∑ i, β i t z) - ∑ i, β i u z| ≤ _
    calc
      _ ≤ ∑ i, |β i t z - β i u z| := abs_sub_sum_le_sum_abs
      _ ≤ ∑ _ : Fin 3, 2 * v * |t-u| := Finset.sum_le_sum fun i _ =>
        (hβ.parameterShift i u t z hz).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz.2 hv) (abs_nonneg _))
      _ = _ := by simp [nsmul_eq_mul]; ring
  have he : |r u z - r u z'| ≤ 3*v*|z-z'| := by
    change |(∑ i, β i u z) - ∑ i, β i u z'| ≤ _
    calc
      _ ≤ ∑ i, |β i u z - β i u z'| := abs_sub_sum_le_sum_abs
      _ ≤ ∑ i, |principalDenominator u i| * v * |z-z'| :=
        Finset.sum_le_sum fun i _ => hβ.energyShift i u z' z
      _ = (∑ i, |principalDenominator u i|) * v * |z-z'| := by
        rw [Finset.sum_mul, Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (principalDenominator_sum_abs_le_three (regularChamber_mem_Icc hτ hu)) hv) (abs_nonneg _)
  calc
    _ = |(r t z-r u z) + (r u z-r u z')| := by congr 1; ring
    _ ≤ |r t z-r u z| + |r u z-r u z'| := abs_add_le _ _
    _ ≤ _ := add_le_add ht he

/-- Admitted triples satisfy the reference sum and secular residuals, and the
spectral comparison laws give the signed crossing bound across their chamber. -/
theorem regularFiber_estimates {τ w v : ℝ} {c : Fin 2} {β : Fin 3 → ℝ → ℝ → ℝ}
    (hv : 0 ≤ v) (hv' : v ≤ 1/100) (hτ : 0 < τ) (hw : w < 1/12)
    (hβ : RegularBandComparison v β) : (regularFiber τ w c β).Estimates v τ w := by
  let f := regularFiber τ w c β
  have hresidual (p : ℝ × ℝ) (hp : p ∈ f.points) :
      |f.refSum p.1 p.2 - p.2| ≤ 3*w ∧ |f.secular p.1 p.2| ≤ 3*w/τ := by
    obtain ⟨ht, -, μ, happrox, hsum, hweight⟩ := hp
    exact regular_reference_residual hτ (regularChamber_denom_lower hτ.le ht)
      (fun i => by rw [abs_sub_comm]; exact happrox i) hsum hweight
  refine ⟨?_, ?_, fun p hp => (hresidual p hp).2, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨⟨hp.1, ⟨p, hp⟩⟩, hp.2.1⟩
  · intro p hp
    rw [abs_sub_comm]
    exact (hresidual p hp).1
  · intro p hp p' hp'
    exact regular_sum_shift hv hτ.le hβ hp'.1 hp.2.1
  · intro t ht z _ z' _
    change |(∑ i, β i t z' / principalDenominator t i) -
      (∑ i, β i t z / principalDenominator t i)| ≤ _
    have hb := band_secular_energy_lipschitz (q := v * |z' - z|)
      (fun i => abs_pos.mp (hτ.trans_le (regularChamber_denom_lower hτ.le ht.1 i)))
      (fun i => by simpa only [mul_assoc] using hβ.energyShift i t z z')
    simpa only [← mul_assoc, abs_sub_comm z' z] using hb
  · intro z hz t ht u hu htu
    obtain ⟨p, hp⟩ := ht.2
    have hmove : |f.refSum t z - f.refSum p.1 p.2| ≤ 6*v + 3*v := by
      have h := regular_sum_shift (w := w) hv hτ.le hβ hp.1 hz (t := t) (z' := p.2)
      have htmove := regularChamber_dist_le_one hτ.le ht.1 hp.1
      have hzmove : |z-p.2| ≤ 1 := abs_le.mpr
        ⟨by linarith [hz.1, hp.2.1.2], by linarith [hz.2, hp.2.1.1]⟩
      linarith [mul_le_mul_of_nonneg_left htmove (show 0 ≤ 6*v by positivity),
        mul_le_mul_of_nonneg_left hzmove (show 0 ≤ 3*v by positivity)]
    have hsum : 1-3*w-9*v ≤ ∑ i, β i t z :=
      band_reference_lower hp.2.1.1 (hresidual p hp).1 hmove
    have hprod (i : Fin 3) : principalDenominator t i * principalDenominator u i ≤ 4 := by
      calc
        _ ≤ |principalDenominator t i * principalDenominator u i| := le_abs_self _
        _ = |principalDenominator t i| * |principalDenominator u i| := abs_mul _ _
        _ ≤ 2*2 := mul_le_mul
          (principalDenominator_abs_le_two (regularChamber_mem_Icc hτ.le ht.1) i)
          (principalDenominator_abs_le_two (regularChamber_mem_Icc hτ.le hu.1) i)
          (abs_nonneg _) (by norm_num)
        _ = _ := by norm_num
    exact regular_secular_secant (sub_pos.mpr htu) hv hv' (zero_le_one.trans hz.1) hz.2 hw
      (fun i => by unfold principalDenominator; ring)
      (regularChamber_denom_mul_pos hτ ht.1 hu.1) hprod
      (principalDenominator_sum_abs_le_three (regularChamber_mem_Icc hτ.le ht.1))
      hsum (fun i => hβ.ratio i t u z htu hz (regularChamber_denom_mul_pos hτ ht.1 hu.1 i))
      (fun i => by simpa only [abs_of_pos (sub_pos.mpr htu)] using hβ.parameterShift i t u z hz)

/-- The projected admitted energies of one regular chamber and triple have
diameter at most the regular-band width bound. -/
theorem regularFiber_energy_span {τ w v : ℝ} {c : Fin 2} {β : Fin 3 → ℝ → ℝ → ℝ}
    (hv : 0 ≤ v) (hv' : v ≤ 1/100) (hτ : 0 < τ) (hw : w < 1/12)
    (hβ : RegularBandComparison v β) {z z' : ℝ}
    (hz : z ∈ Prod.snd '' (regularFiber τ w c β).points)
    (hz' : z' ∈ Prod.snd '' (regularFiber τ w c β).points) :
    |z-z'| ≤ bandDStar v τ * w :=
  (regularFiber τ w c β).energy_span (regularFiber_estimates hv hv' hτ hw hβ) hv hv' hτ z hz z' hz'

end Maxwell
