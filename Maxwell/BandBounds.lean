import Maxwell.Cover
import Mathlib.Analysis.Real.Pi.Bounds

/-! Real-variable estimates for the finite grating seed. The spectral inputs to
these estimates are the bounds on reference values supplied by min–max and the
one-dimensional band construction. -/

namespace Maxwell

noncomputable section

/-- Coefficient obtained on eliminating the distance between pole parameters. -/
def bandDStar (v τ : ℝ) : ℝ := (6 + 288 * v / τ) / (1 - 3 * v - 144 * v ^ 2)

/-- Residual of the energy sum in a pole region. -/
def poleError (w v τ ζ : ℝ) : ℝ := 2 * w + (7 + 4 * v) * τ + 8 * ζ

theorem band_denominator_pos {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/100) :
    0 < 1 - 3 * v - 144 * v ^ 2 := by
  nlinarith [mul_nonneg hv (sub_nonneg.mpr hv')]

theorem bandDStar_pos {v τ : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/100) (hτ : 0 < τ) :
    0 < bandDStar v τ := by
  exact div_pos (by positivity) (band_denominator_pos hv hv')

/-- Removal of the regular chamber parameter from the two coupled inequalities. -/
theorem regular_elimination {v τ w dt dz : ℝ}
    (hv : 0 ≤ v) (hv' : v ≤ 1/100) (_hτ : 0 < τ)
    (ht : dt ≤ 8 * (6 * w / τ + 3 * v * dz))
    (hz : dz ≤ 6 * w + 6 * v * dt + 3 * v * dz) :
    dz ≤ bandDStar v τ * w := by
  have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ 6 * v by positivity)
  have h' : dz * (1 - 3 * v - 144 * v ^ 2) ≤ (6 + 288 * v / τ) * w := by
    linarith [show 6 * v * (8 * (6 * w / τ + 3 * v * dz)) =
      288 * v / τ * w + 144 * v ^ 2 * dz by ring]
  unfold bandDStar
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (band_denominator_pos hv hv')).2 h'

/-- A phase-uniform lattice interval containing the low Fourier modes. -/
def bandModeWindow (P : ℕ) : Finset ℤ :=
  let M : ℤ := ((P + 2) / 2 : ℕ)
  Finset.Icc (-M) M

/-- For phases in `[-π,π]`, a mode of kinetic energy at most four belongs to
the common comparison interval. -/
theorem mem_bandModeWindow_of_le_four {P : ℕ} (hP : 0 < P) {θ : ℝ}
    (hθ : |θ| ≤ Real.pi) (m : ℤ)
    (h : ((2 * Real.pi * (m : ℝ) + θ) / P) ^ 2 ≤ 4) :
    m ∈ bandModeWindow P := by
  have hP' : 0 < (P : ℝ) := by exact_mod_cast hP
  have hsq : ((2 * Real.pi * (m : ℝ) + θ) / P) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    norm_num
    exact h
  rw [sq_le_sq, abs_div, abs_of_pos hP', abs_of_pos (by norm_num : (0:ℝ)<2)] at hsq
  have hnum := (div_le_iff₀ hP').mp hsq
  have hpi : (2:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have htri : 2*Real.pi*|(m:ℝ)| ≤ 2*P + Real.pi := by
    calc
      _ = |(2*Real.pi*(m:ℝ)+θ)-θ| := by
        simp [abs_mul, abs_of_pos Real.pi_pos]
      _ ≤ |2*Real.pi*(m:ℝ)+θ| + |θ| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (2*Real.pi*(m:ℝ)+θ) (-θ)
      _ ≤ _ := add_le_add hnum hθ
  have habs : 2*|(m:ℝ)| ≤ (P:ℝ) + 1 := by
    apply (mul_le_mul_iff_right₀ Real.pi_pos).mp
    linarith [mul_le_mul_of_nonneg_right hpi hP'.le]
  have hlo : -((P:ℤ)+1) ≤ 2*m := by
    have h' : -((P:ℝ)+1) ≤ 2*(m:ℝ) := by linarith [neg_le_abs (m:ℝ)]
    exact_mod_cast h'
  have hhi : 2*m ≤ (P:ℤ)+1 := by
    have h' : 2*(m:ℝ) ≤ (P:ℝ)+1 := by linarith [le_abs_self (m:ℝ)]
    exact_mod_cast h'
  simp only [bandModeWindow, Finset.mem_Icc]
  constructor <;> omega

/-- The comparison lattice interval has at most `P + 3` elements. -/
theorem card_bandModeWindow_le (P : ℕ) : (bandModeWindow P).card ≤ P + 3 := by
  rw [bandModeWindow, Int.card_Icc]
  omega

/-- Phase-uniform count of Fourier modes with kinetic energy at most four. -/
theorem band_free_mode_count_of_le_four {P : ℕ} (hP : 0 < P) {θ : ℝ}
    (hθ : |θ| ≤ Real.pi) (modes : Finset ℤ)
    (h : ∀ m ∈ modes, ((2 * Real.pi * (m : ℝ) + θ) / P) ^ 2 ≤ 4) :
    modes.card ≤ P + 3 := by
  have hsubset : modes ⊆ bandModeWindow P :=
    fun m hm => mem_bandModeWindow_of_le_four hP hθ m (h m hm)
  exact (Finset.card_le_card hsubset).trans (card_bandModeWindow_le P)

/-- Phase-uniform count of Fourier modes that can lie below the comparison
energy three. A Floquet phase is represented in the interval [-π,π]. -/
theorem band_free_mode_count {P : ℕ} (hP : 0 < P) {θ v : ℝ}
    (hθ : |θ| ≤ Real.pi) (hv : v ≤ 1/100)
    (modes : Finset ℤ)
    (h : ∀ m ∈ modes, ((2 * Real.pi * (m:ℝ) + θ) / P)^2 - 4*v ≤ 3) :
    modes.card ≤ P+3 := by
  apply band_free_mode_count_of_le_four hP hθ modes
  intro m hm
  linarith [h m hm]

/-- A monotone, positively homogeneous variational value (such as an ordered
min–max value on normalized trial vectors) has nonincreasing energy divided
by the signed coupling. The kinetic form is nonnegative. -/
theorem band_ratio_minmax {ι : Type*} (E : (ι → ℝ) → ℝ) (hmono : Monotone E)
    (hh : ∀ (r : ℝ), 0 < r → ∀ q, E (fun i ↦ r * q i) = r * E q)
    (K V : ι → ℝ) (hK : ∀ i, 0 ≤ K i) {a b : ℝ} (hab : 0 < a*b) (hlt : a < b) :
    E (fun i ↦ K i - b*V i) / b ≤ E (fun i ↦ K i - a*V i) / a := by
  let q (d : ℝ) := fun i ↦ K i - d*V i
  change E (q b) / b ≤ E (q a) / a
  have ha : a ≠ 0 := left_ne_zero_of_mul (ne_of_gt hab)
  have diff (i : ι) : q b i - (b/a)*q a i = (1-b/a)*K i := by
    dsimp [q]
    field_simp
    ring
  rcases (mul_pos_iff.mp hab) with ⟨ha', hb⟩ | ⟨ha', hb⟩
  · have hr : 1 ≤ b/a := (le_div_iff₀ ha').2 (by linarith)
    have hle : q b ≤ fun i ↦ (b/a)*q a i := fun i ↦ by
      linarith only [diff i, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (hK i)]
    apply (div_le_iff₀ hb).2
    calc
      E (q b) ≤ E (fun i ↦ (b/a)*q a i) := hmono hle
      _ = (b/a)*E (q a) := hh _ (div_pos hb ha') _
      _ = _ := by ring
  · have hr : b/a ≤ 1 := (div_le_iff_of_neg ha').2 (by linarith)
    have hle : (fun i ↦ (b/a)*q a i) ≤ q b := fun i ↦ by
      linarith only [diff i, mul_nonneg (sub_nonneg.mpr hr) (hK i)]
    apply (div_le_iff_of_neg hb).2
    calc
      E (q a)/a*b = (b/a)*E (q a) := by ring
      _ = E (fun i ↦ (b/a)*q a i) := (hh _ (div_pos_of_neg_of_neg hb ha') _).symm
      _ ≤ E (q b) := hmono hle

/-- Uniform shifts of normalized trial forms give the matching variation of the
ordered reference energies. -/
theorem band_minmax_shift {ι : Type*} (E : (ι → ℝ) → ℝ) (hmono : Monotone E)
    (htrans : ∀ (q : ι → ℝ) (r : ℝ), E (fun i ↦ q i + r) = E q + r)
    {q q' : ι → ℝ} {r : ℝ} (h : ∀ i, |q' i - q i| ≤ r) : |E q' - E q| ≤ r := by
  have h₁ : q' ≤ fun i ↦ q i + r := fun i ↦ by linarith [(abs_le.mp (h i)).2]
  have h₂ : q ≤ fun i ↦ q' i + r := fun i ↦ by linarith [(abs_le.mp (h i)).1]
  have h₃ := hmono h₁
  have h₄ := hmono h₂
  rw [htrans] at h₃ h₄
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Changes of energy produce no inverse power of the distance to the poles
in the secular function. Each axial shift contains the cancelling factor. -/
theorem band_secular_energy_lipschitz {x y d : Fin 3 → ℝ} {q : ℝ}
    (hd : ∀ i, d i ≠ 0) (h : ∀ i, |x i-y i| ≤ |d i| * q) :
    |(∑ i, x i/d i) - ∑ i, y i/d i| ≤ 3*q := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |x i/d i-y i/d i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, q := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_div, abs_div]
      apply (div_le_iff₀ (abs_pos.mpr (hd i))).2
      simpa [mul_comm] using h i
    _ = _ := by simp [nsmul_eq_mul]

/-- A ratio secant estimate, including both signs of the axial denominator.
The ratio monotonicity and eigenvalue shift bound are the min–max inputs. -/
theorem band_ratio_secant {a b x y k : ℝ}
    (hab : 0 < a*b) (_hlt : a < b)
    (hmono : y/b ≤ x/a) (hshift : |y-x| ≤ k*(b-a)) :
    y/b - x/a ≤ -(b-a) * max (x-k*|a|) 0 / (a*b) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul (ne_of_gt hab)
  have hb : b ≠ 0 := right_ne_zero_of_mul (ne_of_gt hab)
  by_cases h : x-k*|a| ≤ 0
  · rw [max_eq_right h]
    simpa using sub_nonpos.mpr hmono
  · rw [max_eq_left (le_of_not_ge h)]
    apply (le_div_iff₀ hab).2
    have heq : (y/b - x/a) * (a*b) = (y-x)*a - x*(b-a) := by
      field_simp
      ring
    rw [heq]
    have hprod : (y-x)*a ≤ k*(b-a)*|a| := le_trans (le_abs_self ((y-x)*a)) (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hshift (abs_nonneg a))
    linarith

/-- Replacing a common-sign denominator by the upper bound four in a secant. -/
private theorem weaken_secant {q p d s : ℝ} (hq : 0 ≤ q) (hd : 0 < d)
    (hd' : d ≤ 4) (hs : 0 ≤ s) (h : p ≤ -s*q/d) : p ≤ -s*q/4 := by
  apply h.trans
  simp only [neg_mul, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (mul_nonneg hs hq) hd hd'

/-- The sum of the three ratios decreases at speed at least 1/8, including
eigenvalue crossings. Each ratio can have either sign of denominator. -/
theorem regular_strict_secant {step : ℝ} {p q d : Fin 3 → ℝ}
    (hstep : 0 < step) (hq : ∀ i, 0 ≤ q i) (hd : ∀ i, 0 < d i)
    (hd' : ∀ i, d i ≤ 4) (hsum : (1/2 : ℝ) ≤ ∑ i, q i)
    (hsec : ∀ i, p i ≤ -step * q i / d i) :
    (∑ i, p i) ≤ -step / 8 := by
  calc
    (∑ i, p i) ≤ ∑ i, -step * q i / 4 :=
      Finset.sum_le_sum fun i _ ↦ weaken_secant (hq i) (hd i) (hd' i) hstep.le (hsec i)
    _ = -step * (∑ i, q i) / 4 := by rw [← Finset.sum_div, Finset.mul_sum]
    _ ≤ -step / 8 := by nlinarith [mul_nonneg hstep.le (sub_nonneg.mpr hsum)]

/-- The admissible-triple anchor propagates across a unit chamber and unit
energy window by the two Lipschitz estimates for the reference sum. -/
theorem band_reference_lower {s s₀ z₀ w v : ℝ} (hz₀ : 1 ≤ z₀)
    (hanchor : |s₀-z₀| ≤ 3*w) (hmove : |s-s₀| ≤ 6*v + 3*v) :
    1 - 3*w - 9*v ≤ s := by
  linarith [(abs_le.mp hanchor).1, (abs_le.mp hmove).1]

theorem band_positive_parts {x d : Fin 3 → ℝ} {v w z : ℝ}
    (hv : 0 ≤ v) (hv' : v ≤ 1/100) (hz : 0 ≤ z) (hz' : z ≤ 2)
    (hw : w < 1/12) (hd : (∑ i, |d i|) ≤ 3)
    (hx : 1 - 3*w - 9*v ≤ ∑ i, x i) :
    (1/2 : ℝ) < ∑ i, max (x i - z*v*|d i|) 0 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun (i : Fin 3) _ ↦ le_max_left (x i - z*v*|d i|) 0)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  have h1 := mul_le_mul_of_nonneg_left hd (mul_nonneg hz hv)
  have h2 := mul_le_mul_of_nonneg_right hz' hv
  linarith

/-- Combining the three same-chamber min–max comparisons and the reference
sum lower bound yields the signed secular secant used by a regular fiber. -/
theorem regular_secular_secant {step v z w : ℝ} {a b x y : Fin 3 → ℝ}
    (hstep : 0 < step) (hv : 0 ≤ v) (hv' : v ≤ 1/100)
    (hz : 0 ≤ z) (hz' : z ≤ 2) (hw : w < 1/12)
    (hstepi : ∀ i, b i-a i = step)
    (hd : ∀ i, 0 < a i*b i) (hd' : ∀ i, a i*b i ≤ 4) (hdsum : (∑ i, |a i|) ≤ 3)
    (hsum : 1-3*w-9*v ≤ ∑ i, x i)
    (hmono : ∀ i, y i/b i ≤ x i/a i)
    (hshift : ∀ i, |y i-x i| ≤ z*v*step) :
    (∑ i, y i/b i) - (∑ i, x i/a i) ≤ -step/8 := by
  rw [← Finset.sum_sub_distrib]
  apply regular_strict_secant (q := fun i ↦ max (x i-z*v*|a i|) 0)
    (d := fun i ↦ a i*b i) hstep (fun i ↦ le_max_right _ _) hd hd'
    (band_positive_parts hv hv' hz hz' hw hdsum hsum).le
  intro i
  rw [← hstepi i]
  exact band_ratio_secant (hd i) (by linarith [hstepi i]) (hmono i)
    (by simpa only [hstepi i] using hshift i)

/-- The global energy bounds on an admitted axial energy suffice for the
coarse estimate used on either side of a pole. -/
theorem pole_uniform_energy {energy v : ℝ} (hv : v ≤ 1/100)
    (h₁ : -4*v ≤ energy) (h₂ : energy ≤ 2+8*v) : |energy| ≤ 21/8 := by
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The polynomial separation relation controls the small axial energy. This
form applies at the exact pole as well as in its punctured neighborhood. -/
theorem pole_axial_bound {m x y a b c τ : ℝ} (hτ : 0 ≤ τ)
    (hpol : m*b*c + x*a*c + y*a*b = 0)
    (ha : |a| ≤ τ) (hb : 3/4 ≤ |b|) (hc : 3/4 ≤ |c|)
    (hx : |x| ≤ 21/8) (hy : |y| ≤ 21/8) : |m| ≤ 7*τ := by
  have hb0 : 0 < |b| := by linarith
  have hc0 : 0 < |c| := by linarith
  have hb' := abs_pos.mp hb0
  have hc' := abs_pos.mp hc0
  have heq : m = -a*(x/b + y/c) := by
    field_simp
    linarith
  rw [heq, abs_mul, abs_neg]
  have hxb : |x/b| ≤ 7/2 := by rw [abs_div]; apply (div_le_iff₀ hb0).2; linarith
  have hyc : |y/c| ≤ 7/2 := by rw [abs_div]; apply (div_le_iff₀ hc0).2; linarith
  have hxy : |x/b + y/c| ≤ 7 := by linarith [abs_add_le (x/b) (y/c)]
  calc
    _ ≤ τ*7 := mul_le_mul ha hxy (abs_nonneg _) hτ
    _ = _ := by ring

/-- Changing the pole parameter and the grating profile changes each
multiplication potential by at most the stated whole-line perturbation bound. -/
theorem pole_potential_perturbation {z d d₀ a a₀ v τ ζ : ℝ} (hz : |z| ≤ 2)
    (hd : |d-d₀| ≤ τ) (hd₀ : |d₀| ≤ 2) (ha : |a| ≤ v) (ha₀ : |a-a₀| ≤ ζ) :
    |z*d*a-z*d₀*a₀| ≤ 2*v*τ + 4*ζ := by
  have hτ : 0 ≤ τ := (abs_nonneg _).trans hd
  have h₁ : |z| * |d-d₀| ≤ 2*τ :=
    mul_le_mul hz hd (abs_nonneg _) (by norm_num)
  have h₂ : |z| * |d₀| ≤ 2*2 :=
    mul_le_mul hz hd₀ (abs_nonneg _) (by norm_num)
  have h₃ := mul_le_mul h₁ ha (abs_nonneg _) (by positivity)
  have h₄ := mul_le_mul h₂ ha₀ (abs_nonneg _) (by norm_num)
  rw [show z*d*a-z*d₀*a₀ = z*(d-d₀)*a + z*d₀*(a-a₀) by ring]
  calc
    _ ≤ |z*(d-d₀)*a| + |z*d₀*(a-a₀)| := abs_add_le _ _
    _ ≤ _ := by
      simp only [abs_mul]
      linarith

theorem pole_reference_residual {m x y bx byy z w v τ ζ : ℝ}
    (hsum : z = m+x+y) (hpole : |m| ≤ 7*τ)
    (hx : |x-bx| ≤ w + 2*v*τ + 4*ζ) (hy : |y-byy| ≤ w + 2*v*τ + 4*ζ) :
    |z-(bx+byy)| ≤ poleError w v τ ζ := by
  rw [hsum, show m+x+y-(bx+byy) = m+(x-bx)+(y-byy) by ring]
  unfold poleError
  linarith [abs_add_le (m+(x-bx)) (y-byy), abs_add_le m (x-bx)]

/-- Two points admitted to a fixed pole pair fit in the stated pole interval. -/
theorem pole_pair_diameter {z z' s s' e v : ℝ} (hv' : v ≤ 1/100)
    (hz : |z-s| ≤ e) (hz' : |z'-s'| ≤ e) (hs : |s-s'| ≤ 3*v*|z-z'|) :
    |z-z'| ≤ 2*e/(1-3*v) := by
  have htri : |z-z'| ≤ |z-s| + |s-s'| + |s'-z'| := by
    simpa only [Real.dist_eq] using dist_triangle4 z s s' z'
  rw [abs_sub_comm s' z'] at htri
  apply (le_div_iff₀ (by linarith : 0 < 1-3*v)).2
  linarith

/-- The signed secant estimate gives a distance estimate in both directions. -/
theorem band_secant_distance {A : Set ℝ} {g : ℝ → ℝ}
    (h : ∀ t ∈ A, ∀ u ∈ A, t < u → g u - g t ≤ -(u-t)/8)
    {t u : ℝ} (ht : t ∈ A) (hu : u ∈ A) : |t-u|/8 ≤ |g t-g u| := by
  rcases lt_trichotomy t u with hlt | rfl | hlt
  · have h' := h t ht u hu hlt
    rw [abs_of_nonpos (by linarith : t-u ≤ 0)]
    linarith [le_abs_self (g t-g u)]
  · simp
  · have h' := h u hu t ht hlt
    rw [abs_of_nonneg (by linarith : 0 ≤ t-u)]
    linarith [neg_le_abs (g t-g u)]

/-- The energy span of any two points of one regular triple, obtained directly
from the reference-sum and secular residuals and from the crossing estimates.
Here gc is the secular value at the second parameter and the first energy. -/
theorem regular_pair_diameter {v τ w t u z z' s s' g gc g' : ℝ}
    (hv : 0 ≤ v) (hv' : v ≤ 1/100) (hτ : 0 < τ)
    (hs : |z-s| ≤ 3*w) (hs' : |z'-s'| ≤ 3*w)
    (hg : |g| ≤ 3*w/τ) (hg' : |g'| ≤ 3*w/τ)
    (hsec : |t-u|/8 ≤ |g-gc|)
    (hgmove : |g'-gc| ≤ 3*v*|z-z'|)
    (hsmove : |s-s'| ≤ 6*v*|t-u| + 3*v*|z-z'|) :
    |z-z'| ≤ bandDStar v τ * w := by
  apply regular_elimination (dt := |t-u|) hv hv' hτ
  · have htri : |g-gc| ≤ |g| + |g'| + |g'-gc| := by
      simpa only [Real.dist_eq, sub_zero, zero_sub, abs_neg] using dist_triangle4 g 0 g' gc
    rw [show 6*w/τ = 2*(3*w/τ) by ring]
    linarith
  · have htri : |z-z'| ≤ |z-s| + |s-s'| + |s'-z'| := by
      simpa only [Real.dist_eq] using dist_triangle4 z s s' z'
    rw [abs_sub_comm s' z'] at htri
    linarith

/-- Full regular-band residual bounds for the three axial reference values. -/
theorem regular_reference_residual {a b d : Fin 3 → ℝ} {z w τ : ℝ}
    (hτ : 0 < τ) (hd : ∀ i, τ ≤ |d i|) (hab : ∀ i, |b i-a i| ≤ w)
    (hz : ∑ i, a i = z) (hg : ∑ i, a i/d i = 0) :
    |(∑ i, b i) - z| ≤ 3*w ∧ |∑ i, b i/d i| ≤ 3*w/τ := by
  constructor
  · rw [← hz, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |b i-a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 3, w := Finset.sum_le_sum fun i _ ↦ hab i
      _ = _ := by simp [nsmul_eq_mul]
  · rw [← sub_zero (∑ i, b i/d i), ← hg, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |b i/d i-a i/d i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 3, w/τ := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sub_div, abs_div]
        exact div_le_div₀ ((abs_nonneg _).trans (hab i)) (hab i) hτ (hd i)
      _ = _ := by simp [nsmul_eq_mul]; ring

/-- The stage-one parameter choice guarantees the pole error budget. -/
theorem pole_error_budget {b w v τ ζ : ℝ} (hb : 0 < b)
    (hwidth : b^2*w < 1/1024) (hv : v ≤ 1/100)
    (hτ : τ = 1/(8192*b^2)) (hζ : ζ ≤ τ) :
    b^2 * poleError w v τ ζ < 1/256 := by
  have hτ' : b^2*τ = 1/8192 := by rw [hτ]; field_simp
  have hζ' := mul_le_mul_of_nonneg_left hζ (sq_nonneg b)
  unfold poleError
  rw [show b^2*(2*w + (7+4*v)*τ + 8*ζ) =
    2*(b^2*w) + (7+4*v)*(b^2*τ) + 8*(b^2*ζ) by ring, hτ']
  linarith

theorem pole_total_budget {b e v : ℝ}
    (he : b^2*e < 1/256) (hv : v ≤ 1/100) :
    3*b^2*(2*e/(1-3*v)) < 1/16 := by
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (by linarith : 0 < 1-3*v)).2
  linarith

/-- A bounded-diameter subset of the line is covered by one compact interval
of the same width bound. The extrema need not belong to the set. -/
theorem compact_interval_for_band {s : Set ℝ} {W : ℝ} (hW : 0 ≤ W)
    (h : ∀ x ∈ s, ∀ y ∈ s, |x-y| ≤ W) :
    ∃ l r : ℝ, l ≤ r ∧ r-l ≤ W ∧ s ⊆ Set.Icc l r := by
  by_cases hs : s.Nonempty
  · obtain ⟨x, hx⟩ := hs
    have hlo : BddBelow s := ⟨x-W, fun y hy ↦ by
      have := le_trans (le_abs_self _) (h x hx y hy)
      linarith⟩
    have hhi : BddAbove s := ⟨x+W, fun y hy ↦ by
      have := le_trans (le_abs_self _) (h y hy x hx)
      linarith⟩
    refine ⟨sInf s, sSup s, (csInf_le hlo hx).trans (le_csSup hhi hx), ?_, ?_⟩
    · apply sub_le_iff_le_add.mpr
      apply csSup_le ⟨x, hx⟩
      intro y hy
      rw [add_comm]
      apply sub_le_iff_le_add.mp
      apply le_csInf ⟨x, hx⟩
      intro a ha
      have := le_trans (le_abs_self _) (h y hy a ha)
      linarith
    · exact fun y hy ↦ ⟨csInf_le hlo hy, le_csSup hhi hy⟩
  · refine ⟨0, 0, le_rfl, by simpa using hW, ?_⟩
    exact fun y hy ↦ (hs ⟨y, hy⟩).elim

abbrev PoleBandIndex (b : ℕ) := Fin 3 × Fin b × Fin b
abbrev RegularBandIndex (b : ℕ) := Fin 2 × Fin b × Fin b × Fin b
abbrev SeedBandIndex (b₁ b₂ : ℕ) := Sum (PoleBandIndex b₁) (RegularBandIndex b₂)

/-- Number of candidate intervals when empty fibers are retained as singleton
intervals of length zero. -/
theorem seed_band_interval_count (b₁ b₂ : ℕ) :
    Fintype.card (SeedBandIndex b₁ b₂) = 3*b₁^2 + 2*b₂^3 := by
  simp [SeedBandIndex, PoleBandIndex, RegularBandIndex]
  ring

/-- From the admitted-energy fibers construct actual closed intervals and bound
their total length, counted with multiplicity. -/
theorem seed_band_interval_cover {b₁ b₂ : ℕ}
    (pole : PoleBandIndex b₁ → Set ℝ) (regular : RegularBandIndex b₂ → Set ℝ)
    (target : Set ℝ) {Wp Wr : ℝ} (hWp : 0 ≤ Wp) (hWr : 0 ≤ Wr)
    (hp : ∀ i, ∀ x ∈ pole i, ∀ y ∈ pole i, |x-y| ≤ Wp)
    (hr : ∀ i, ∀ x ∈ regular i, ∀ y ∈ regular i, |x-y| ≤ Wr)
    (hcover : target ⊆ (⋃ i, pole i) ∪ (⋃ i, regular i))
    (hpb : 3*(b₁:ℝ)^2*Wp < 1/16) (hrb : 2*(b₂:ℝ)^3*Wr < 1/16) :
    ∃ c : Maxwell.Cover.Family (SeedBandIndex b₁ b₂),
      target ⊆ c.carrier ∧ c.totalLength < 1/8 := by
  classical
  choose Lp Rp hporder hpwidth hpcover using fun i ↦ compact_interval_for_band hWp (hp i)
  choose Lr Rr hrorder hrwidth hrcover using fun i ↦ compact_interval_for_band hWr (hr i)
  refine ⟨⟨Sum.elim Lp Lr, Sum.elim Rp Rr, fun i ↦ ?_⟩, ?_, ?_⟩
  · cases i with
    | inl j => exact hporder j
    | inr j => exact hrorder j
  · intro x hx
    rcases hcover hx with hx | hx
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨Sum.inl i, hpcover i hi⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨Sum.inr i, hrcover i hi⟩
  · unfold Maxwell.Cover.Family.totalLength
    rw [Fintype.sum_sum_type]
    have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hpwidth i)
    have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hrwidth i)
    simp [PoleBandIndex, RegularBandIndex, nsmul_eq_mul] at h₁ h₂ ⊢
    linarith

/-- One collection of admitted points with a common triple and chamber. -/
structure RegularBandFiber where
  chamber : Set ℝ
  points : Set (ℝ × ℝ)
  refSum : ℝ → ℝ → ℝ
  secular : ℝ → ℝ → ℝ

/-- The reference estimates before eliminating the chamber parameter. -/
structure RegularBandFiber.Estimates (f : RegularBandFiber) (v τ w : ℝ) : Prop where
  domain : f.points ⊆ f.chamber ×ˢ Set.Icc 1 2
  sumError : ∀ p ∈ f.points, |p.2 - f.refSum p.1 p.2| ≤ 3*w
  secularError : ∀ p ∈ f.points, |f.secular p.1 p.2| ≤ 3*w/τ
  sumVariation : ∀ p ∈ f.points, ∀ p' ∈ f.points,
    |f.refSum p.1 p.2 - f.refSum p'.1 p'.2| ≤ 6*v*|p.1-p'.1| + 3*v*|p.2-p'.2|
  secularVariation : ∀ t ∈ f.chamber, ∀ z ∈ Set.Icc (1:ℝ) 2, ∀ z' ∈ Set.Icc (1:ℝ) 2,
    |f.secular t z' - f.secular t z| ≤ 3*v*|z-z'|
  secant : ∀ z ∈ Set.Icc (1:ℝ) 2, ∀ t ∈ f.chamber, ∀ u ∈ f.chamber, t < u →
    f.secular u z - f.secular t z ≤ -(u-t)/8

theorem RegularBandFiber.energy_span (f : RegularBandFiber) {v τ w : ℝ}
    (h : f.Estimates v τ w) (hv : 0 ≤ v) (hv' : v ≤ 1/100) (hτ : 0 < τ)
    (x : ℝ) (hx : x ∈ Prod.snd '' f.points) (y : ℝ) (hy : y ∈ Prod.snd '' f.points) :
    |x-y| ≤ bandDStar v τ*w := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨p', hp', rfl⟩ := hy
  obtain ⟨ht, hz⟩ := h.domain hp
  obtain ⟨hu, hz'⟩ := h.domain hp'
  exact regular_pair_diameter hv hv' hτ (h.sumError p hp) (h.sumError p' hp')
    (h.secularError p hp) (h.secularError p' hp')
    (band_secant_distance (h.secant p.2 hz) ht hu) (h.secularVariation p'.1 hu p.2 hz p'.2 hz')
    (h.sumVariation p hp p' hp')

/-- The pole and regular reference estimates, the two stage widths, and the
spectral admission implication give an interval cover of total length below
one eighth and an explicit closed gap in the physical squared-energy window. -/
theorem seed_cover_and_gap {b₁ b₂ : ℕ} (hb : 0 < b₁) {v τ ζ w₁ w₂ : ℝ}
    (hv : 0 ≤ v) (hv' : v ≤ 1/100) (hζ₀ : 0 ≤ ζ) (hζ : ζ ≤ τ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hτ : τ = 1/(8192*(b₁:ℝ)^2))
    (hstage₁ : (b₁:ℝ)^2*w₁ < 1/1024)
    (hstage₂ : 2*(b₂:ℝ)^3*bandDStar v τ*w₂ < 1/16)
    (pole : PoleBandIndex b₁ → Set ℝ) (poleSum : PoleBandIndex b₁ → ℝ → ℝ)
    (hp : ∀ i, ∀ z ∈ pole i, |z - poleSum i z| ≤ poleError w₁ v τ ζ)
    (hplip : ∀ i, ∀ z ∈ pole i, ∀ z' ∈ pole i, |poleSum i z - poleSum i z'| ≤ 3*v*|z-z'|)
    (reg : RegularBandIndex b₂ → RegularBandFiber) (hr : ∀ i, (reg i).Estimates v τ w₂)
    (spectrum : Set ℝ) (hadmit : spectrum ∩ Set.Icc 1 2 ⊆
      (⋃ i, pole i) ∪ (⋃ i, Prod.snd '' (reg i).points)) :
    ∃ c : Cover.Family (SeedBandIndex b₁ b₂),
      spectrum ∩ Set.Icc 1 2 ⊆ c.carrier ∧ c.totalLength < 1/8 ∧
      ∃ r x : ℝ, r = 1/(4*((3*(b₁:ℝ)^2 + 2*(b₂:ℝ)^3) + 1)) ∧ 0 < r ∧
        1 < x-r ∧ x+r < 2 ∧ Disjoint (Set.Icc (x-r) (x+r)) spectrum := by
  have hb' : 0 < (b₁:ℝ) := by exact_mod_cast hb
  have hτ' : 0 < τ := by rw [hτ]; positivity
  have he := pole_error_budget hb' hstage₁ hv' hτ hζ
  have hden : 0 < 1-3*v := by linarith
  have he₀ : 0 ≤ poleError w₁ v τ ζ := by unfold poleError; positivity
  have hD := bandDStar_pos hv hv' hτ'
  obtain ⟨c, hc, hlen⟩ := seed_band_interval_cover pole (fun i ↦ Prod.snd '' (reg i).points)
    (spectrum ∩ Set.Icc 1 2) (div_nonneg (mul_nonneg (by norm_num) he₀) hden.le)
    (mul_nonneg hD.le hw₂)
    (fun i x hx y hy ↦ pole_pair_diameter hv' (hp i x hx) (hp i y hy) (hplip i x hx y hy))
    (fun i ↦ (reg i).energy_span (hr i) hv hv' hτ') hadmit (pole_total_budget he hv')
    (by linarith only [hstage₂])
  let n := (Fintype.card (SeedBandIndex b₁ b₂) : ℝ)
  let r := 1/(4*(n+1))
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hcost : 2*(n+1)*r = 1/2 := by
    have hne : n+1 ≠ 0 := by linarith
    dsimp [r]
    field_simp
    ring
  have hbudget : c.totalLength + 2 * ((Fintype.card (SeedBandIndex b₁ b₂) : ℝ)+1) * r <
      (2:ℝ)-1 := by
    change c.totalLength + 2*(n+1)*r < 2-1
    rw [hcost]
    linarith
  obtain ⟨x, hx, hx', hout⟩ := Cover.exists_closed_gap c hrpos hbudget hc
  refine ⟨c, hc, hlen, r, x, ?_, hrpos, hx, hx', hout⟩
  simp [r, n]
  ring

end

end Maxwell
