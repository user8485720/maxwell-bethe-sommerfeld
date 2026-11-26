import Maxwell.ScalarTransfer
import Mathlib.Data.Finset.Max

/-! Frozen fast-variable scalar correctors in arbitrary finite dimension. -/

noncomputable section

namespace MaxwellND

open Maxwell.ScalarTransfer (amplitude amplitude_circle factor factor_pos potential
  potential_deriv sinePrimitive sinePrimitive_deriv)
open scoped BigOperators

abbrev FastSpace (n : ℕ) := Fin n → ℝ

def fastAxis {n : ℕ} (k : Fin n) : FastSpace n :=
  fun j => if j = k then 1 else 0

/-- The derivative along the specified coordinate line. -/
def fastPartial {n : ℕ} (f : FastSpace n → ℝ) (k : Fin n) (y : FastSpace n) : ℝ :=
  deriv (fun t : ℝ => f (y + t • fastAxis k)) 0

theorem fastPartial_eq_fderiv {n : ℕ} {f : FastSpace n → ℝ} {y : FastSpace n}
    (hf : DifferentiableAt ℝ f y) (k : Fin n) :
    fastPartial f k y = fderiv ℝ f y (fastAxis k) := by
  have line : HasDerivAt (fun t : ℝ => y + t • fastAxis k) (fastAxis k) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (fastAxis k)).const_add y)
  have hh : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • fastAxis k) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  exact (hh.comp_hasDerivAt (0 : ℝ) line).deriv

private theorem deriv_translate {f : ℝ → ℝ} {a r : ℝ} (hf : HasDerivAt f r a) :
    HasDerivAt (fun t : ℝ => f (a + t)) r 0 := by
  have hline : HasDerivAt (fun t : ℝ => a + t) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add _
  have hh : HasDerivAt f r (a + 0) := by simpa only [add_zero] using hf
  simpa only [Function.comp_apply, mul_one] using hh.comp (0 : ℝ) hline

/-- The increasing-order telescope for any finite set of coordinates. -/
theorem sum_prefix_mul_sub_one {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (g : ι → ℝ) :
    (∑ j ∈ s, (g j - 1) * ∏ m ∈ s.filter (· < j), g m) =
      (∏ j ∈ s, g j) - 1 := by
  induction s using Finset.induction_on_max with
  | h0 => simp
  | step a s hlt ih =>
    have ha : a ∉ s := fun hm => (lt_irrefl a) (hlt a hm)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hf : (insert a s).filter (· < a) = s := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hm, hh⟩
        · exact (lt_irrefl _ hh).elim
        · exact hm
      · intro hm
        exact ⟨Or.inr hm, hlt m hm⟩
    rw [hf]
    have hs : ∀ j ∈ s, (insert a s).filter (· < j) = s.filter (· < j) := by
      intro j hj
      ext m
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hm, hh⟩
        · exact ((not_lt_of_ge (hlt j hj).le) hh).elim
        · exact ⟨hm, hh⟩
      · rintro ⟨hm, hh⟩
        exact ⟨Or.inr hm, hh⟩
    have he := Finset.sum_congr rfl
      (fun j hj => congrArg (fun u : Finset ι => (g j - 1) * ∏ m ∈ u, g m) (hs j hj))
    rw [he, ih]
    ring

def fastFactors {n : ℕ} (h : Fin n → ℝ) (y : FastSpace n) (j : Fin n) : ℝ :=
  factor (h j) (y j)

def fastPrefix {n : ℕ} (i j : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase i).filter (· < j)

def fastEntry {n : ℕ} (lam : ℝ) (h : Fin n → ℝ) (i j : Fin n) (y : FastSpace n) : ℝ :=
  lam * (sinePrimitive (h j) (y j) * ∏ m ∈ fastPrefix i j, fastFactors h y m)

/-- The skew tensor for the corrected flux in column \(i\). -/
def fastSkew {n : ℕ} (lam : ℝ) (h : Fin n → ℝ) (i j l : Fin n) (y : FastSpace n) : ℝ :=
  if j = i then
    if l = i then 0 else -fastEntry lam h i l y
  else if l = i then fastEntry lam h i j y else 0

theorem fastSkew_antisymm {n : ℕ} (lam : ℝ) (h : Fin n → ℝ)
    (i j l : Fin n) (y : FastSpace n) :
    fastSkew lam h i j l y = -fastSkew lam h i l j y := by
  by_cases hj : j = i <;> by_cases hl : l = i <;> simp [fastSkew, hj, hl]

theorem fastSkew_differentiable {n : ℕ} (lam : ℝ) (h : Fin n → ℝ)
    (i j l : Fin n) : Differentiable ℝ (fastSkew lam h i j l) := by
  have he (r : Fin n) : Differentiable ℝ (fastEntry lam h i r) := by
    unfold fastEntry sinePrimitive fastFactors factor
    fun_prop (disch := exact Real.pi_ne_zero)
  by_cases hj : j = i
  · by_cases hl : l = i
    · have hz : fastSkew lam h i j l = fun _ => (0 : ℝ) := by
        funext y
        simp [fastSkew, hj, hl]
      rw [hz]
      exact differentiable_const 0
    · have hn : fastSkew lam h i j l = -(fastEntry lam h i l) := by
        funext y
        simp [fastSkew, hj, hl]
      rw [hn]
      exact (he l).neg
  · by_cases hl : l = i
    · have hp : fastSkew lam h i j l = fastEntry lam h i j := by
        funext y
        simp [fastSkew, hj, hl]
      rw [hp]
      exact he j
    · have hz : fastSkew lam h i j l = fun _ => (0 : ℝ) := by
        funext y
        simp [fastSkew, hj, hl]
      rw [hz]
      exact differentiable_const 0

private theorem fastEntry_partial_source {n : ℕ} (lam : ℝ) (h : Fin n → ℝ)
    (i j : Fin n) (y : FastSpace n) :
    fastPartial (fastEntry lam h i j) j y =
      lam * ((fastFactors h y j - 1) * ∏ m ∈ fastPrefix i j, fastFactors h y m) := by
  have hp : ∀ t : ℝ,
      (∏ m ∈ fastPrefix i j, fastFactors h (y + t • fastAxis j) m) =
      ∏ m ∈ fastPrefix i j, fastFactors h y m := by
    intro t
    apply Finset.prod_congr rfl
    intro m hm
    have hmj : m < j := (Finset.mem_filter.mp hm).2
    simp [fastFactors, fastAxis, ne_of_lt hmj]
  have hEq : (fun t : ℝ => fastEntry lam h i j (y + t • fastAxis j)) =
      fun t => lam * (sinePrimitive (h j) (y j + t) *
        ∏ m ∈ fastPrefix i j, fastFactors h y m) := by
    funext t
    simp [fastEntry, hp, fastAxis]
  have hp'' : HasDerivAt (fun t : ℝ => sinePrimitive (h j) (y j + t))
      (fastFactors h y j - 1) 0 := by
    exact deriv_translate (sinePrimitive_deriv (h j) (y j))
  exact (congrArg (fun f : ℝ → ℝ => deriv f 0) hEq).trans
    ((hp''.mul_const _).const_mul lam).deriv

private theorem fastEntry_partial_target {n : ℕ} (lam : ℝ) (h : Fin n → ℝ)
    {i j : Fin n} (hj : j ≠ i) (y : FastSpace n) :
    fastPartial (fastEntry lam h i j) i y = 0 := by
  have hEq : (fun t : ℝ => fastEntry lam h i j (y + t • fastAxis i)) =
      fun _ => fastEntry lam h i j y := by
    funext t
    have hp : (∏ m ∈ fastPrefix i j, fastFactors h (y + t • fastAxis i) m) =
        ∏ m ∈ fastPrefix i j, fastFactors h y m := by
      apply Finset.prod_congr rfl
      intro m hm
      have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1
      simp [fastFactors, fastAxis, hmi]
    simp [fastEntry, hp, fastAxis, hj]
  simp [fastPartial, hEq]

/-- Actual divergence of the skew tensor, including vanishing transverse components. -/
theorem fastSkew_divergence {n : ℕ} (lam : ℝ) (h : Fin n → ℝ)
    (i l : Fin n) (y : FastSpace n) :
    (∑ j, fastPartial (fastSkew lam h i j l) j y) =
      lam * ((∏ j ∈ Finset.univ.erase i, fastFactors h y j) - 1) * fastAxis i l := by
  classical
  by_cases hl : l = i
  · subst l
    have hz : fastPartial (fastSkew lam h i i i) i y = 0 := by
      simp [fastSkew, fastPartial]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hz, add_zero]
    have ht : ∀ j ∈ Finset.univ.erase i,
        fastPartial (fastSkew lam h i j i) j y =
          lam * ((fastFactors h y j - 1) * ∏ m ∈ fastPrefix i j, fastFactors h y m) := by
      intro j hj
      have he : fastSkew lam h i j i = fastEntry lam h i j := by
        funext z
        simp [fastSkew, (Finset.mem_erase.mp hj).1]
      rw [he, fastEntry_partial_source]
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]
    unfold fastPrefix
    rw [sum_prefix_mul_sub_one]
    simp [fastAxis]
  · have hz : ∀ j : Fin n, fastPartial (fastSkew lam h i j l) j y = 0 := by
      intro j
      by_cases hj : j = i
      · subst j
        have hh := fastEntry_partial_target lam h hl y
        unfold fastPartial at hh ⊢
        simp [fastSkew, hl, hh]
      · simp [fastSkew, hl, hj, fastPartial]
    simp [hz, fastAxis, hl]

/-- The divergence identity expressed directly using Fréchet derivatives. -/
theorem fastSkew_fderiv_divergence {n : ℕ} (lam : ℝ) (h : Fin n → ℝ)
    (i l : Fin n) (y : FastSpace n) :
    (∑ j, fderiv ℝ (fastSkew lam h i j l) y (fastAxis j)) =
      lam * ((∏ j ∈ Finset.univ.erase i, fastFactors h y j) - 1) * fastAxis i l := by
  rw [← fastSkew_divergence lam h i l y]
  apply Finset.sum_congr rfl
  intro j _
  exact (fastPartial_eq_fderiv (fastSkew_differentiable lam h i j l).differentiableAt j).symm

def fastScalar {n : ℕ} (c : ℝ) (lam : Fin n → ℝ) (y : FastSpace n) : ℝ :=
  c * ∏ j, fastFactors (amplitude c ∘ lam) y j

def fastPotential {n : ℕ} (c : ℝ) (lam : Fin n → ℝ) (i : Fin n) (y : FastSpace n) : ℝ :=
  potential (lam i / c) (amplitude c (lam i)) (y i)

/-- The complete constitutive identity in the frozen fast cell. -/
theorem fastScalar_flux {n : ℕ} {c : ℝ} (hc : 0 < c) (lam : Fin n → ℝ)
    (hpos : ∀ i, 0 < lam i) (hle : ∀ i, lam i ≤ c)
    (i l : Fin n) (y : FastSpace n) :
    fastScalar c lam y * (fastAxis i l + fastPartial (fastPotential c lam i) l y) =
      lam i * fastAxis i l +
      ∑ j, fastPartial (fastSkew (lam i) (amplitude c ∘ lam) i j l) j y := by
  classical
  rw [fastSkew_divergence]
  by_cases hl : l = i
  · subst l
    obtain ⟨h₀,h₁,hcirc⟩ := amplitude_circle hc (hpos i) (hle i)
    have hp := deriv_translate (potential_deriv (div_pos (hpos i) hc) h₀ h₁ hcirc (y i))
    have hd : fastPartial (fastPotential c lam i) i y =
        (lam i / c) / factor (amplitude c (lam i)) (y i) - 1 := by
      simpa [fastPartial, fastPotential, fastAxis] using hp.deriv
    rw [hd, fastScalar, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp [fastAxis, fastFactors]
    field_simp [hc.ne', (factor_pos h₀ h₁ (y i)).ne']
    ring
  · simp [fastAxis, hl, fastPartial, fastPotential, Ne.symm hl]

/-- Uniform contrast bounds for a product of frozen factors. The bounds are
polynomial in the amplitude and approach \(c\) as that amplitude tends to zero. -/
theorem fastScalar_bounds {n : ℕ} {c a : ℝ} (hc : 0 ≤ c) (ha : a ≤ 1)
    (lam : Fin n → ℝ) (hamp : ∀ j, amplitude c (lam j) ≤ a) (y : FastSpace n) :
    c * (1 - a) ^ n ≤ fastScalar c lam y ∧
      fastScalar c lam y ≤ c * (1 + a) ^ n := by
  have hfactor (j : Fin n) : 1 - a ≤ fastFactors (amplitude c ∘ lam) y j ∧
      fastFactors (amplitude c ∘ lam) y j ≤ 1 + a := by
    have hh : 0 ≤ amplitude c (lam j) := Real.sqrt_nonneg _
    have hlo := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (2 * Real.pi * y j)) hh
    have hhi := mul_le_mul_of_nonneg_left (Real.cos_le_one (2 * Real.pi * y j)) hh
    unfold fastFactors factor
    simp only [Function.comp_apply]
    constructor <;> linarith [hamp j]
  have hlo : (∏ j : Fin n, (1 - a)) ≤
      ∏ j, fastFactors (amplitude c ∘ lam) y j :=
    Finset.prod_le_prod (fun _ _ => sub_nonneg.mpr ha) (fun j _ => (hfactor j).1)
  have hhi : (∏ j, fastFactors (amplitude c ∘ lam) y j) ≤ ∏ j : Fin n, (1 + a) :=
    Finset.prod_le_prod (fun j _ => (sub_nonneg.mpr ha).trans (hfactor j).1)
      (fun j _ => (hfactor j).2)
  exact ⟨by simpa [fastScalar] using mul_le_mul_of_nonneg_left hlo hc,
    by simpa [fastScalar] using mul_le_mul_of_nonneg_left hhi hc⟩

/-- The canonical amplitude for diagonal contrast \(\eta\) is at most
\(\sqrt{6\eta}\) with the reference value \(c=1+2\eta\). -/
theorem weak_diagonal_amplitude {eta lam : ℝ} (heta : 0 < eta) (heta' : eta < 1)
    (hlam : |lam - 1| ≤ eta) :
    amplitude (1 + 2 * eta) lam ≤ Real.sqrt (6 * eta) := by
  have hlo := (abs_le.mp hlam).1
  have hhi := (abs_le.mp hlam).2
  have hc : 0 < 1 + 2 * eta := by linarith
  have hpos : 0 < lam := by linarith
  have hs₀ : 0 ≤ lam / (1 + 2 * eta) := (div_pos hpos hc).le
  have hs₁ : lam / (1 + 2 * eta) ≤ 1 :=
    (div_le_one hc).mpr (by linarith)
  have hr : 1 - lam / (1 + 2 * eta) ≤ 3 * eta := by
    have hdiv : ((1 + 2 * eta) - lam) / (1 + 2 * eta) ≤ 3 * eta :=
      (div_le_iff₀ hc).mpr (by nlinarith [sq_nonneg eta])
    simpa only [sub_div, div_self hc.ne'] using hdiv
  unfold amplitude
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (1 - lam / (1 + 2 * eta))]

/-- Pointwise positivity and a uniform contrast bound for the canonical
weak-diagonal construction, independent of the frozen fast variable. -/
theorem fastScalar_weak_contrast {n : ℕ} {eta : ℝ} (heta : 0 < eta)
    (heta' : 6 * eta < 1) (lam : Fin n → ℝ)
    (hlam : ∀ i, |lam i - 1| ≤ eta) (y : FastSpace n) :
    0 < fastScalar (1 + 2 * eta) lam y ∧
    |fastScalar (1 + 2 * eta) lam y - 1| ≤
      max (1 - (1 + 2 * eta) * (1 - Real.sqrt (6 * eta)) ^ n)
        ((1 + 2 * eta) * (1 + Real.sqrt (6 * eta)) ^ n - 1) := by
  have hc : 0 < 1 + 2 * eta := by linarith
  have hs : Real.sqrt (6 * eta) < 1 := by
    have hh := Real.sqrt_lt_sqrt (by positivity : 0 ≤ 6 * eta) heta'
    simpa using hh
  obtain ⟨hlo, hhi⟩ := fastScalar_bounds hc.le hs.le lam
    (fun i => weak_diagonal_amplitude heta (by linarith) (hlam i)) y
  refine ⟨(mul_pos hc (pow_pos (sub_pos.mpr hs) n)).trans_le hlo, ?_⟩
  rw [abs_le]
  constructor
  · have := le_max_left (1 - (1 + 2 * eta) * (1 - Real.sqrt (6 * eta)) ^ n)
      ((1 + 2 * eta) * (1 + Real.sqrt (6 * eta)) ^ n - 1)
    linarith
  · exact (sub_le_sub_right hhi 1).trans (le_max_right _ _)

end MaxwellND
