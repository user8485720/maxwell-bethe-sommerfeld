import Maxwell.BandBounds
import Maxwell.HillPotentialComparison

/-! # Regular Hill chambers in finite dimension -/

namespace MaxwellND

open Set Maxwell
open Maxwell.Hill
open scoped BoundedContinuousFunction

noncomputable section

def regularDenom {n : ℕ} (axes : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  t - axes i

structure RegularComparison {n : ℕ} (axes : Fin n → ℝ) (v : ℝ)
    (β : Fin n → ℝ → ℝ → ℝ) : Prop where
  parameterShift : ∀ i t u z, z ∈ Icc (1 : ℝ) 2 →
    |β i u z - β i t z| ≤ z * v * |u - t|
  energyShift : ∀ i t z z',
    |β i t z' - β i t z| ≤ |regularDenom axes i t| * v * |z' - z|
  ratio : ∀ i t u z, t < u → z ∈ Icc (1 : ℝ) 2 →
    0 < regularDenom axes i t * regularDenom axes i u →
    β i u z / regularDenom axes i u ≤ β i t z / regularDenom axes i t

def regularPoints {n : ℕ} (axes : Fin n → ℝ) (A : Set ℝ) (w : ℝ)
    (β : Fin n → ℝ → ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ A ∧ p.2 ∈ Icc 1 2 ∧
    ∃ μ : Fin n → ℝ, (∀ i, |β i p.1 p.2 - μ i| ≤ w) ∧
      (∑ i, μ i) = p.2 ∧ (∑ i, μ i / regularDenom axes i p.1) = 0}

private theorem abs_diff_sum {n : ℕ} (x y : Fin n → ℝ) :
    |(∑ i, x i) - (∑ i, y i)| ≤ ∑ i, |x i - y i| := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

private theorem abs_diff_sum_le {n : ℕ} {x y : Fin n → ℝ} {q : ℝ}
    (h : ∀ i, |x i - y i| ≤ q) : |(∑ i, x i) - (∑ i, y i)| ≤ (n : ℝ) * q :=
  (abs_diff_sum x y).trans <| by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

private theorem divided_diff_bound {x y d q : ℝ} (hd : d ≠ 0)
    (h : |x-y| ≤ |d| * q) : |x/d-y/d| ≤ q := by
  rw [← sub_div, abs_div]
  exact (div_le_iff₀ (abs_pos.mpr hd)).2 (by simpa [mul_comm] using h)

/-- The common-sign secant bound across one chamber is controlled by the
sum of the axial reference levels even when individual levels are negative. -/
theorem regular_secular_secant {n : ℕ} {step q D : ℝ}
    {a b x y : Fin n → ℝ} (hs : 0 < step) (hD : 0 < D)
    (hstep : ∀ i, b i - a i = step) (hpos : ∀ i, 0 < a i * b i)
    (hbound : ∀ i, a i * b i ≤ D^2)
    (hsum : (1/2 : ℝ) ≤ (∑ i, x i) - q * (∑ i, |a i|))
    (hmono : ∀ i, y i/b i ≤ x i/a i) (hshift : ∀ i, |y i-x i| ≤ q*step) :
    (∑ i, y i/b i) - (∑ i, x i/a i) ≤ -(step / (2*D^2)) := by
  let r : Fin n → ℝ := fun i => max (x i - q*|a i|) 0
  have hr : (1/2 : ℝ) ≤ ∑ i, r i := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => le_max_left (x i - q*|a i|) 0)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    exact hsum.trans h
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, -step * r i / D^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hlt : a i < b i := sub_pos.mp (by rw [hstep i]; exact hs)
      have h := Maxwell.band_ratio_secant (hpos i) hlt
        (hmono i) (by rw [hstep i]; exact hshift i)
      rw [hstep i] at h
      apply h.trans
      simp only [neg_mul, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left
        (mul_nonneg hs.le (le_max_right _ _)) (hpos i) (hbound i)
    _ = -step * (∑ i, r i) / D^2 := by rw [← Finset.sum_div, Finset.mul_sum]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonpos_left hr (neg_nonpos.mpr hs.le)
      have h' := div_le_div_of_nonneg_right h (sq_nonneg D)
      calc
        _ ≤ -step * (1/2 : ℝ) / D^2 := h'
        _ = _ := by field_simp

private theorem secant_distance {A : Set ℝ} {g : ℝ → ℝ} {M t u : ℝ}
    (h : ∀ t ∈ A, ∀ u ∈ A, t < u → g u - g t ≤ -((u-t) / M))
    (ht : t ∈ A) (hu : u ∈ A) : |t-u| / M ≤ |g t-g u| := by
  rcases lt_trichotomy t u with hlt | rfl | hlt
  · rw [abs_sub_comm t u, abs_of_pos (sub_pos.mpr hlt)]
    linarith [h t ht u hu hlt, le_abs_self (g t-g u)]
  · simp
  · rw [abs_of_pos (sub_pos.mpr hlt)]
    linarith [h u hu t ht hlt, neg_le_abs (g t-g u)]

/-- In a chamber of length at most one, any two admitted points for one fixed
tuple of Hill indices have the displayed uniform energy diameter. The
contrast and width budgets preserve a positive summed slope and permit
elimination of the chamber parameter. -/
theorem regular_energy_span {n : ℕ} {axes : Fin n → ℝ} {A : Set ℝ}
    {β : Fin n → ℝ → ℝ → ℝ} {v w τ D : ℝ}
    (hβ : RegularComparison axes v β) (hv : 0 ≤ v) (hτ : 0 < τ) (hD : 0 < D)
    (hA : ∀ t ∈ A, ∀ u ∈ A, |t-u| ≤ 1)
    (hlower : ∀ t ∈ A, ∀ i, τ ≤ |regularDenom axes i t|)
    (hupper : ∀ t ∈ A, ∀ i, |regularDenom axes i t| ≤ D)
    (hsign : ∀ t ∈ A, ∀ u ∈ A, ∀ i, 0 < regularDenom axes i t * regularDenom axes i u)
    (hwidth : (n : ℝ) * w ≤ 1/4)
    (hcontrast : (n : ℝ) * v * (2 + 3*D) ≤ 1/4)
    {p p' : ℝ × ℝ} (hp : p ∈ regularPoints axes A w β)
    (hp' : p' ∈ regularPoints axes A w β) :
    |p.2-p'.2| ≤ (4*(n : ℝ) + 16*D^2*((n : ℝ)*v)*n/τ) * w := by
  let S (t z : ℝ) := ∑ i, β i t z
  let G (t z : ℝ) := ∑ i, β i t z / regularDenom axes i t
  let N : ℝ := n
  have hN : 0 ≤ N := by positivity
  have hNV : 0 ≤ N*v := mul_nonneg hN hv
  have hnz (t : ℝ) (ht : t ∈ A) (i : Fin n) : regularDenom axes i t ≠ 0 :=
    abs_pos.mp (hτ.trans_le (hlower t ht i))
  have hres (r : ℝ × ℝ) (hr : r ∈ regularPoints axes A w β) :
      |S r.1 r.2 - r.2| ≤ N*w ∧ |G r.1 r.2| ≤ N*w/τ := by
    obtain ⟨ht, -, μ, hμ, hsum, hG⟩ := hr
    refine ⟨?_, ?_⟩
    · simpa only [S, ← hsum] using abs_diff_sum_le hμ
    · change |∑ i, β i r.1 r.2 / regularDenom axes i r.1| ≤ N*w/τ
      rw [← sub_zero (∑ i, β i r.1 r.2 / regularDenom axes i r.1), ← hG,
        show N*w/τ = N*(w/τ) by ring]
      apply abs_diff_sum_le
      intro i
      rw [← sub_div, abs_div]
      exact (div_le_div_of_nonneg_right (hμ i) (abs_nonneg _)).trans
        (div_le_div_of_nonneg_left (le_trans (abs_nonneg _) (hμ i)) hτ (hlower r.1 ht i))
  have hS (t u z z' : ℝ) (hu : u ∈ A) (hz : z ∈ Icc (1 : ℝ) 2) :
      |S t z - S u z'| ≤ 2*(N*v)*|t-u| + (N*v)*D*|z-z'| := by
    have ht : |S t z - S u z| ≤ N*(2*v*|t-u|) := by
      apply abs_diff_sum_le
      exact fun i => (hβ.parameterShift i u t z hz).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz.2 hv) (abs_nonneg _))
    have he : |S u z - S u z'| ≤ N*(D*v*|z-z'|) := by
      apply abs_diff_sum_le
      exact fun i => (hβ.energyShift i u z' z).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hupper u hu i) hv) (abs_nonneg _))
    have hb := dist_triangle (S t z) (S u z) (S u z')
    simp only [Real.dist_eq] at hb
    linarith
  have hG (t z z' : ℝ) (ht : t ∈ A) :
      |G t z' - G t z| ≤ (N*v)*|z'-z| := by
    rw [mul_assoc]
    apply abs_diff_sum_le
    exact fun i => divided_diff_bound (hnz t ht i)
      (by simpa only [mul_assoc] using hβ.energyShift i t z z')
  have hsec (z : ℝ) (hz : z ∈ Icc (1 : ℝ) 2) (t : ℝ) (ht : t ∈ A)
      (u : ℝ) (hu : u ∈ A) (hlt : t < u) :
      G u z - G t z ≤ -((u-t)/(2*D^2)) := by
    apply regular_secular_secant (x := fun i => β i t z) (y := fun i => β i u z)
      (a := fun i => regularDenom axes i t) (b := fun i => regularDenom axes i u)
      (q := z*v) (sub_pos.mpr hlt) hD
    · intro i
      simp only [regularDenom]
      ring
    · exact hsign t ht u hu
    · intro i
      calc
        _ ≤ |regularDenom axes i t * regularDenom axes i u| := le_abs_self _
        _ = _ := abs_mul _ _
        _ ≤ D * D := mul_le_mul (hupper t ht i) (hupper u hu i) (abs_nonneg _) hD.le
        _ = _ := by ring
    · have hd : (∑ i, |regularDenom axes i t|) ≤ N*D := by
        simpa [N, nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ)
          (fun i _ => hupper t ht i)
      have hzv : 0 ≤ z*v := mul_nonneg (zero_le_one.trans hz.1) hv
      have hcost := mul_le_mul_of_nonneg_left hd hzv
      have hcost' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hz.2 hv) (mul_nonneg hN hD.le)
      have htime := mul_le_mul_of_nonneg_left (hA t ht p.1 hp.1) (show 0 ≤ 2*(N*v) by positivity)
      have henergy : |z-p.2| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1, hp.2.1.2],
        by linarith [hz.2, hp.2.1.1]⟩
      have henergy' := mul_le_mul_of_nonneg_left henergy (mul_nonneg hNV hD.le)
      change 1/2 ≤ S t z - z*v*(∑ i, |regularDenom axes i t|)
      change N*w ≤ 1/4 at hwidth
      change N*v*(2+3*D) ≤ 1/4 at hcontrast
      linarith [hS t p.1 z p.2 hp.1 hz, (abs_le.mp (hres p hp).1).1,
        (abs_le.mp (hS t p.1 z p.2 hp.1 hz)).1, hp.2.1.1]
    · exact fun i => hβ.ratio i t u z hlt hz (hsign t ht u hu i)
    · intro i
      simpa only [abs_of_pos (sub_pos.mpr hlt)] using hβ.parameterShift i t u z hz
  have hGdist := secant_distance (hsec p.2 hp.2.1) hp.1 hp'.1
  have hGtri : |G p.1 p.2 - G p'.1 p.2| ≤
      |G p.1 p.2| + |G p'.1 p'.2| + |G p'.1 p'.2 - G p'.1 p.2| := by
    simpa only [Real.dist_eq, sub_zero, zero_sub, abs_neg] using
      dist_triangle4 (G p.1 p.2) 0 (G p'.1 p'.2) (G p'.1 p.2)
  have htBound : |p.1-p'.1| ≤ 2*D^2*(2*(N*w/τ) + (N*v)*|p.2-p'.2|) := by
    rw [mul_comm (2*D^2)]
    apply (div_le_iff₀ (show 0 < 2*D^2 by positivity)).1
      (show |p.1-p'.1|/(2*D^2) ≤ 2*(N*w/τ) + (N*v)*|p.2-p'.2| by
        have hmove := hG p'.1 p.2 p'.2 hp'.1
        rw [abs_sub_comm p'.2 p.2] at hmove
        linarith [(hres p hp).2, (hres p' hp').2, hmove])
  have hStri : |p.2-p'.2| ≤ |S p.1 p.2 - p.2| +
      |S p.1 p.2 - S p'.1 p'.2| + |S p'.1 p'.2 - p'.2| := by
    simpa only [Real.dist_eq, abs_sub_comm p.2 (S p.1 p.2)] using
      dist_triangle4 p.2 (S p.1 p.2) (S p'.1 p'.2) p'.2
  have hzt := mul_le_mul_of_nonneg_left htBound (show 0 ≤ 2*(N*v) by positivity)
  have hDcontrast : N*v*D ≤ 1/12 := by
    change N*v*(2+3*D) ≤ 1/4 at hcontrast
    linarith
  have habsorb : N*v*D + 4*D^2*(N*v)^2 ≤ 1/2 := by
    nlinarith [mul_nonneg (mul_nonneg hNV hD.le) (sub_nonneg.mpr hDcontrast)]
  have hzt' := mul_le_mul_of_nonneg_right habsorb (abs_nonneg (p.2-p'.2))
  have hbound : |p.2-p'.2| ≤ 4*(N*w) + 16*D^2*(N*v)*(N*w/τ) := by
    linarith [(hres p hp).1, (hres p' hp').1, hS p.1 p'.1 p.2 p'.2 hp'.1 hp.2.1]
  calc
    _ ≤ 4*(N*w) + 16*D^2*(N*v)*(N*w/τ) := hbound
    _ = _ := by dsimp [N]; ring

/-- The canonical ordered Hill reference at a fixed momentum in each axis. -/
def hillRegularReference {n : ℕ} {P : ℝ} [Fact (0 < P)]
    (axes : Fin n → ℝ) (p : ℝ →ᵇ ℝ) (hp : Function.Periodic p P)
    (j : Fin n → ℕ) (k : Fin n → ℝ) (i : Fin n) (t z : ℝ) : ℝ :=
  physicalBandLevel (j i) ((-regularDenom axes i t * z) • p)
    (scaledPotential_periodic p hp (-regularDenom axes i t * z)) (k i)

private theorem hillLevel_congr {P : ℝ} [Fact (0 < P)] {V W : ℝ →ᵇ ℝ}
    (h : V = W) (hV : Function.Periodic V P) (hW : Function.Periodic W P)
    (j : ℕ) (k : ℝ) :
    physicalBandLevel j V hV k = physicalBandLevel j W hW k := by
  subst W
  rfl

/-- Ordered Hill min–max supplies the chamber comparisons in every dimension,
including on negative signed-coupling branches and at level crossings. -/
theorem hillRegularReference_comparison {n : ℕ} {P : ℝ} [Fact (0 < P)]
    (axes : Fin n → ℝ) (p : ℝ →ᵇ ℝ) (hp : Function.Periodic p P)
    {v : ℝ} (hb : ∀ x, |p x| ≤ v) (j : Fin n → ℕ) (k : Fin n → ℝ) :
    RegularComparison axes v (hillRegularReference axes p hp j k) := by
  constructor
  · intro i t u z hz
    have h := physicalBandLevel_scaled_abs_sub_le (j i) p hp (k i)
      (-regularDenom axes i t * z) (-regularDenom axes i u * z) hb
    change |hillRegularReference axes p hp j k i u z -
      hillRegularReference axes p hp j k i t z| ≤ _ at h
    rw [show -regularDenom axes i u * z - -regularDenom axes i t * z = -(u-t)*z by
      unfold regularDenom; ring, abs_mul, abs_neg,
      abs_of_nonneg (zero_le_one.trans hz.1)] at h
    exact h.trans_eq (by ring)
  · intro i t z z'
    have h := physicalBandLevel_scaled_abs_sub_le (j i) p hp (k i)
      (-regularDenom axes i t * z) (-regularDenom axes i t * z') hb
    change |hillRegularReference axes p hp j k i t z' -
      hillRegularReference axes p hp j k i t z| ≤ _ at h
    rw [show -regularDenom axes i t * z' - -regularDenom axes i t * z =
      -regularDenom axes i t * (z'-z) by ring, abs_mul, abs_neg] at h
    exact h.trans_eq (by ring)
  · intro i t u z htu _ hprod
    let V : ℝ →ᵇ ℝ := (-z) • p
    let hV : Function.Periodic V P := scaledPotential_periodic p hp (-z)
    have hd : regularDenom axes i t ≤ regularDenom axes i u := by
      unfold regularDenom
      linarith
    have hsign : 0 < regularDenom axes i t ∨ regularDenom axes i u < 0 := by
      rcases mul_pos_iff.mp hprod with hh | hh
      · exact Or.inl hh.1
      · exact Or.inr hh.2
    have hr := physicalBandLevel_scaled_ratio_antitone (j i) V hV (k i) hd hsign
    have heq (r : ℝ) : physicalBandLevel (j i) (regularDenom axes i r • V)
        (scaledPotential_periodic V hV (regularDenom axes i r)) (k i) =
        hillRegularReference axes p hp j k i r z := by
      unfold hillRegularReference
      apply hillLevel_congr
      dsimp [V]
      rw [smul_smul, show regularDenom axes i r * -z = -regularDenom axes i r * z by ring]
    rwa [heq u, heq t] at hr

/-- The diameter bound for admitted axial energies matched to one tuple of
canonical ordered Hill indices. Choosing zero in every axis gives the
periodic-phase reference used in a regular cover. -/
theorem hillRegularReference_energy_span {n : ℕ} {P : ℝ} [Fact (0 < P)]
    {axes : Fin n → ℝ} {A : Set ℝ} {p : ℝ →ᵇ ℝ} {hp : Function.Periodic p P}
    {j : Fin n → ℕ} {k : Fin n → ℝ} {v w τ D : ℝ}
    (hb : ∀ x, |p x| ≤ v) (hτ : 0 < τ) (hD : 0 < D)
    (hA : ∀ t ∈ A, ∀ u ∈ A, |t-u| ≤ 1)
    (hlower : ∀ t ∈ A, ∀ i, τ ≤ |regularDenom axes i t|)
    (hupper : ∀ t ∈ A, ∀ i, |regularDenom axes i t| ≤ D)
    (hsign : ∀ t ∈ A, ∀ u ∈ A, ∀ i, 0 < regularDenom axes i t * regularDenom axes i u)
    (hwidth : (n : ℝ) * w ≤ 1/4)
    (hcontrast : (n : ℝ) * v * (2 + 3*D) ≤ 1/4)
    {r r' : ℝ × ℝ}
    (hr : r ∈ regularPoints axes A w (hillRegularReference axes p hp j k))
    (hr' : r' ∈ regularPoints axes A w (hillRegularReference axes p hp j k)) :
    |r.2-r'.2| ≤ (4*(n : ℝ) + 16*D^2*((n : ℝ)*v)*n/τ) * w :=
  regular_energy_span (hillRegularReference_comparison axes p hp hb j k)
    ((abs_nonneg (p 0)).trans (hb 0)) hτ hD hA hlower hupper hsign hwidth hcontrast hr hr'

end

end MaxwellND
