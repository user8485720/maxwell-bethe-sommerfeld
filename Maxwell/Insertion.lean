import Mathlib

/-! Collar insertion in the unit cell.  The field estimates below accept the
seed resolvent bound and the localized commutator bound as inputs. The
finite-set argument uses only a count of periodic-fiber frequencies and a
bound on the distance from a composite frequency to that finite set. -/

namespace Maxwell

noncomputable section

open scoped NNReal

section Cutoff

variable {X : Type*} [PseudoMetricSpace X]

/-- Clipped affine profile in the distance to the cell faces. -/
def collarCutoff (faces : Set X) (a b : ℝ) (x : X) : ℝ :=
  max 0 (min 1 ((b - Metric.infDist x faces)/(b-a)))

theorem collarCutoff_bounds (faces : Set X) (a b : ℝ) (x : X) :
    collarCutoff faces a b x ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem collarCutoff_inner (faces : Set X) {a b : ℝ} (hab : a < b) (x : X)
    (hx : Metric.infDist x faces ≤ a) : collarCutoff faces a b x = 1 := by
  have hh : 1 ≤ (b - Metric.infDist x faces)/(b-a) :=
    (le_div_iff₀ (sub_pos.2 hab)).2 (by linarith)
  simp [collarCutoff, min_eq_left hh]

theorem collarCutoff_outer (faces : Set X) {a b : ℝ} (hab : a < b) (x : X)
    (hx : b ≤ Metric.infDist x faces) : collarCutoff faces a b x = 0 := by
  have hh : (b - Metric.infDist x faces)/(b-a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hab).le
  exact max_eq_left ((min_le_right _ _).trans hh)

/-- This gives Lipschitz constant `16 / w` for each of the eight equal
steps between widths `w / 2` and `w`. -/
theorem collarCutoff_lipschitz (faces : Set X) {a b : ℝ} (hab : a < b) :
    LipschitzWith ⟨(b-a)⁻¹, inv_nonneg.2 (sub_pos.2 hab).le⟩
      (collarCutoff faces a b) := by
  let K : ℝ≥0 := ⟨(b-a)⁻¹, inv_nonneg.2 (sub_pos.2 hab).le⟩
  have h : LipschitzWith K (fun x => (b-Metric.infDist x faces)/(b-a)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hxy := (Metric.lipschitz_infDist_pt faces).dist_le_mul x y
    have heq : (b - Metric.infDist x faces) - (b - Metric.infDist y faces) =
        -(Metric.infDist x faces - Metric.infDist y faces) := by ring
    rw [Real.dist_eq, ← sub_div, heq, abs_div, abs_neg, abs_of_pos (sub_pos.2 hab)]
    change _ / (b-a) ≤ (b-a)⁻¹ * dist x y
    rw [mul_comm, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (sub_pos.2 hab).le
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hxy
  exact (h.const_min 1).const_max 0

end Cutoff

section Field

variable {D H : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {D' H' : Type*} [AddCommGroup D'] [Module ℂ D']
  [NormedAddCommGroup H'] [NormedSpace ℂ H']

/-- A uniform operator-norm bound on the inverse of the shifted seed
operator controls every residual. The inverse is required only to be a
left inverse on the operator domain, as is sufficient for localization. -/
theorem resolvent_gain_of_left_inverse
    (A ι : D →ₗ[ℂ] H) (ω : ℂ) (R : H →L[ℂ] H) {gap : ℝ} (hg : 0 < gap)
    (hR : ‖R‖ ≤ 1 / gap) (hleft : ∀ v, R (A v - ω • ι v) = ι v)
    (v : D) : gap * ‖ι v‖ ≤ ‖A v - ω • ι v‖ := by
  have hi : ‖ι v‖ ≤ ‖A v - ω • ι v‖ / gap := by
    calc
      ‖ι v‖ = ‖R (A v - ω • ι v)‖ := congrArg norm (hleft v).symm
      _ ≤ ‖R‖ * ‖A v - ω • ι v‖ := R.le_opNorm _
      _ ≤ (1/gap) * ‖A v - ω • ι v‖ := mul_le_mul_of_nonneg_right hR (norm_nonneg _)
      _ = ‖A v - ω • ι v‖ / gap := by ring
  simpa only [mul_comm gap] using (le_div_iff₀ hg).1 hi

/-- The curl operators may be unbounded and the two media may differ away
from the collar. The cutoff takes the composite domain into the seed domain;
the inclusions commute with multiplication by the cutoff. -/
theorem cutoff_residual_eq_commutator
    (A ι : D →ₗ[ℂ] H) (B κ : D' →ₗ[ℂ] H')
    (χD : D' →ₗ[ℂ] D) (χH : H' →ₗ[ℂ] H)
    (u : D') (ω : ℂ) (heig : B u = ω • κ u) (hχ : ι (χD u) = χH (κ u)) :
    A (χD u) - ω • ι (χD u) = A (χD u) - χH (B u) := by
  rw [heig, hχ, map_smul]

/-- One strip estimate. The seed resolvent estimate may be applied to
arbitrary domain elements, including the localized field. -/
theorem cutoff_one_strip
    (A ι : D →ₗ[ℂ] H) (B κ : D' →ₗ[ℂ] H')
    (χD : D' →ₗ[ℂ] D) (χH : H' →ₗ[ℂ] H)
    (u : D') (ω : ℂ) {gap comm outer : ℝ} (hgap : 0 < gap)
    (heig : B u = ω • κ u) (hχ : ι (χD u) = χH (κ u))
    (hseed : ∀ v : D, gap * ‖ι v‖ ≤ ‖A v - ω • ι v‖)
    (hcomm : ‖A (χD u) - χH (B u)‖ ≤ comm * outer) :
    ‖ι (χD u)‖ ≤ (comm / gap) * outer := by
  have hr := hseed (χD u)
  rw [cutoff_residual_eq_commutator A ι B κ χD χH u ω heig hχ] at hr
  rw [div_mul_eq_mul_div, le_div_iff₀ hgap, mul_comm]
  exact hr.trans hcomm

/-- A normalized mode loses at most the norm of its discarded part. The
gain estimate converts the residual into an upper bound for the spectral
margin. This applies to the periodic domain after the final cutoff. -/
theorem margin_le_twice_residual
    (A ι : D →ₗ[ℂ] H) (v : D) (u : H) (ω : ℂ) {margin r : ℝ}
    (hu : ‖u‖ = 1) (hcut : ‖u - ι v‖ ≤ 1/2) (hm : 0 ≤ margin)
    (hgain : ∀ y : D, margin * ‖ι y‖ ≤ ‖A y - ω • ι y‖)
    (hres : ‖A v - ω • ι v‖ ≤ r) :
    margin ≤ 2 * r := by
  have htri := norm_sub_norm_le u (ι v)
  rw [hu] at htri
  have hnorm : (1/2 : ℝ) ≤ ‖ι v‖ := by linarith
  have h := (mul_le_mul_of_nonneg_left hnorm hm).trans ((hgain v).trans hres)
  linarith

end Field

/-- Uniform residual estimate for a possibly unbounded operator which is
diagonal in a Hilbert basis.  The estimate includes every basis vector,
so zero and negative eigenfrequencies are treated on the same footing.
The proof sums the individual coordinate inequalities using Parseval. -/
theorem spectral_gain_of_hilbert_basis {J D H : Type*} [AddCommGroup D]
    [Module ℂ D] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (basis : HilbertBasis J ℂ H) (A ι : D →ₗ[ℂ] H) (μ : J → ℂ)
    (hdiag : ∀ v i, basis.repr (A v) i = μ i * basis.repr (ι v) i)
    {gap : ℝ} (hg : 0 ≤ gap) (ω : ℂ) (hsep : ∀ i, gap ≤ ‖μ i - ω‖) (v : D) :
    gap * ‖ι v‖ ≤ ‖A v - ω • ι v‖ := by
  have parseval (z : H) : HasSum (fun i => ‖basis.repr z i‖^2) (‖z‖^2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) (basis.repr z)
  have hcoord (i : J) : gap^2 * ‖basis.repr (ι v) i‖^2 ≤
      ‖basis.repr (A v - ω • ι v) i‖^2 := by
    rw [map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, hdiag, ← sub_mul, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg (hsep i) _) (sq_nonneg _)
  have hs := hasSum_le hcoord ((parseval (ι v)).mul_left (gap^2)) (parseval _)
  apply (sq_le_sq₀ (mul_nonneg hg (norm_nonneg _)) (norm_nonneg _)).mp
  simpa only [mul_pow] using hs

/-- A periodic quasimode with a strict normalized residual bound has a
nearby eigenfrequency. It is enough to list the eigenfrequencies in the
enlarged window, provided the list contains each frequency within `δ`. -/
theorem frequency_near_quasimode {J D H : Type*} [AddCommGroup D]
    [Module ℂ D] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (basis : HilbertBasis J ℂ H) (A ι : D →ₗ[ℂ] H) (μ : J → ℝ)
    (hdiag : ∀ v i, basis.repr (A v) i = (μ i : ℂ) * basis.repr (ι v) i)
    (v : D) (ω : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (points : Finset ℝ)
    (hlist : ∀ i, |ω - μ i| < δ → μ i ∈ points)
    (hres : ‖A v - (ω : ℂ) • ι v‖ < δ * ‖ι v‖) :
    ∃ y ∈ points, |ω-y| < δ := by
  by_contra! h
  have hsep (i : J) : δ ≤ ‖(μ i : ℂ) - (ω : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    by_contra! hy
    exact (h (μ i) (hlist i hy)).not_gt hy
  exact hres.not_ge (spectral_gain_of_hilbert_basis basis A ι (fun i => (μ i : ℂ))
    hdiag hδ (ω : ℂ) hsep v)

/-- Iteration of successive localized mass bounds, in inner-to-outer order. -/
theorem nested_cutoff_bound (mass : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q) (n : ℕ)
    (hstep : ∀ j < n, mass j ≤ q * mass (j + 1)) :
    mass 0 ≤ q ^ n * mass n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun j hj => hstep j (by omega))
    calc
      mass 0 ≤ q ^ n * mass n := hi
      _ ≤ q ^ n * (q * mass (n+1)) :=
        mul_le_mul_of_nonneg_left (hstep n (by omega)) (pow_nonneg hq _)
      _ = q ^ (n+1) * mass (n+1) := by ring

/-- Eight inner-to-outer estimates for `w = 1 / sqrt N`. Together they
give the strip mass at order `N⁻⁴`; the final cutoff derivative costs
one factor of `sqrt N`. The constants absorb the fixed seed margin. -/
theorem eight_strip_residual (mass : ℕ → ℝ) {N C D₀ res : ℝ}
    (hN : 0 < N) (hC : 0 ≤ C) (hD : 0 ≤ D₀)
    (hstep : ∀ j < 8, mass j ≤ (C / Real.sqrt N) * mass (j+1))
    (houter : mass 8 ≤ 1)
    (hres : res ≤ D₀ * Real.sqrt N * mass 0) :
    mass 0 ≤ C^8 / N^4 ∧ res ≤ D₀ * C^8 / (Real.sqrt N)^7 := by
  have hs := Real.sqrt_pos.2 hN
  have hsq := Real.sq_sqrt hN.le
  have hinner : mass 0 ≤ (C / Real.sqrt N)^8 := by
    have h := nested_cutoff_bound mass (div_nonneg hC hs.le) 8 hstep
    exact h.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left houter (pow_nonneg (div_nonneg hC hs.le) 8))
  constructor
  · have hpow : Real.sqrt N ^ 8 = N^4 := by
      calc
        Real.sqrt N ^ 8 = (Real.sqrt N ^ 2)^4 := by ring
        _ = N^4 := by rw [hsq]
    simpa only [div_pow, hpow] using hinner
  · calc
      res ≤ D₀ * Real.sqrt N * mass 0 := hres
      _ ≤ D₀ * Real.sqrt N * (C / Real.sqrt N)^8 :=
        mul_le_mul_of_nonneg_left hinner (mul_nonneg hD hs.le)
      _ = D₀ * C^8 / Real.sqrt N ^ 7 := by field_simp

/-- Finite pigeonhole principle for spectral points on a real window. A
partition into one more open bin than there are points has an empty bin.
Points on the bin boundaries are allowed. -/
theorem empty_frequency_bin (points : Finset ℝ) {a h : ℝ} (hh : 0 < h) :
    ∃ i : Fin (points.card + 1), ∀ y ∈ points,
      y ≤ a + (i : ℝ) * h ∨ a + ((i : ℝ) + 1) * h ≤ y := by
  classical
  by_contra! hall
  choose y hmem hlo hhi using hall
  let f : Fin (points.card + 1) → ↥points := fun i => ⟨y i, hmem i⟩
  have hsep : ∀ i j : Fin (points.card + 1), i < j → y i < y j := by
    intro i j hij
    have hnat : i.val + 1 ≤ j.val := hij
    have hcast : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hnat
    exact lt_trans (hhi i) (lt_of_le_of_lt
      (by linarith [mul_le_mul_of_nonneg_right hcast hh.le]) (hlo j))
  have hinj : Function.Injective f := by
    intro i j hij
    have heq : y i = y j := congrArg Subtype.val hij
    rcases lt_trichotomy i j with h | h | h
    · exact ((hsep _ _ h).ne heq).elim
    · exact h
    · exact ((hsep _ _ h).ne heq.symm).elim
  have hc := Fintype.card_le_of_injective f hinj
  simp at hc

/-- Counting Fourier lattice points by enclosing the Euclidean ball in a
coordinate cube. The dimension can be specialized to two or three. -/
theorem fourier_lattice_count (d k : ℕ) (vectors : Finset (Fin d → ℤ))
    (henergy : ∀ m ∈ vectors, ∑ i, (m i)^2 ≤ (k : ℤ)^2) :
    vectors.card ≤ (2*k+1)^d := by
  let box := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(k : ℤ)) (k : ℤ)
  have hsub : vectors ⊆ box := by
    intro m hm
    apply Fintype.mem_piFinset.2
    intro i
    have h₁ : (m i)^2 ≤ ∑ j, (m j)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (m j)) (Finset.mem_univ i)
    have h₂ := sq_le_sq.1 (h₁.trans (henergy _ hm))
    rw [abs_of_nonneg (show (0 : ℤ) ≤ (k : ℤ) by positivity)] at h₂
    exact Finset.mem_Icc.2 (abs_le.mp h₂)
  have hsize : (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2*k+1 := by
    rw [Int.card_Icc]
    omega
  exact (Finset.card_le_card hsub).trans_eq (by
    dsimp [box]; rw [Fintype.card_piFinset_const, hsize])

/-- Exact window form of the finite-count argument. If all composite
frequencies in `[a,b]` lie within `δ` of a finite set and `4δ` is
smaller than the bin width, a closed interval of half the bin width
inside the window avoids all composite frequencies. -/
theorem insertion_from_count (points : Finset ℝ) (modes : Set ℝ) {a b δ : ℝ}
    (hab : a < b) (hδ : 4 * δ < (b-a) / ((points.card : ℝ) + 1))
    (hclose : ∀ ω ∈ modes, ω ∈ Set.Icc a b → ∃ y ∈ points, |ω-y| ≤ δ) :
    ∃ l r : ℝ, a < l ∧ r < b ∧
      r-l = (b-a) / ((points.card : ℝ) + 1) / 2 ∧
      Disjoint (Set.Icc l r) modes := by
  let h := (b-a) / ((points.card : ℝ) + 1)
  have hpos : 0 < h := div_pos (by linarith) (by positivity)
  have hwidth : h * ((points.card : ℝ) + 1) = b-a := by
    dsimp [h]; field_simp
  obtain ⟨i, hi⟩ := empty_frequency_bin (a := a) points hpos
  let x := a + (i : ℝ) * h
  have hag : a ≤ x := by
    dsimp [x]; exact le_add_of_nonneg_right (mul_nonneg (by positivity) hpos.le)
  have hcard : (i : ℝ) + 1 ≤ (points.card : ℝ) + 1 := by
    have hi' : i.val + 1 ≤ points.card + 1 := i.isLt
    exact_mod_cast hi'
  have hbg : x+h ≤ b := by
    have h := mul_le_mul_of_nonneg_left hcard hpos.le
    dsimp [x]; nlinarith
  refine ⟨x+h/4, x+3*h/4, by linarith, by linarith, by dsimp [h]; ring, ?_⟩
  apply Set.disjoint_left.2
  intro ω hω hm
  obtain ⟨hl, hr⟩ := hω
  obtain ⟨y, hym, hy⟩ := hclose ω hm ⟨by linarith, by linarith⟩
  obtain ⟨hn, hp⟩ := abs_le.mp hy
  change 4 * δ < h at hδ
  rcases hi y hym with hleft | hright
  · change y ≤ x at hleft
    linarith
  · have : x+h ≤ y := by dsimp [x]; linarith
    linarith

/-- A sufficient scale for the three-dimensional count. After multiplying
the normalized residual `C / (sqrt N)^7` by the number of bins, it is less
than one quarter of the window length. The explicit threshold uses the
weaker majorant `C / N^3`, which already suffices. -/
theorem residual_below_count_spacing {N C K L k : ℝ}
    (hN : 1 ≤ N) (hC : 0 ≤ C) (hK : 0 ≤ K) (hk : 0 ≤ k)
    (hcount : k ≤ K * N^3) (hscale : 4*C*(K+1) < L*N) :
    4 * (C / (Real.sqrt N)^7) < L*N / (k+1) := by
  have hn : 0 < N := by linarith
  have hs := Real.sqrt_pos.2 hn
  have h1 : 1 ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN
  have hsq := Real.sq_sqrt hn.le
  have hpow : N^3 ≤ (Real.sqrt N)^7 := by
    calc
      N^3 = ((Real.sqrt N)^2)^3 := congrArg (fun x : ℝ => x^3) hsq.symm
      _ = (Real.sqrt N)^6 := by ring
      _ ≤ (Real.sqrt N)^6 * Real.sqrt N := le_mul_of_one_le_right (by positivity) h1
      _ = (Real.sqrt N)^7 := by ring
  have hN3 : 1 ≤ N^3 := one_le_pow₀ hN
  have hb : k+1 ≤ (K+1) * Real.sqrt N^7 := by
    calc
      k+1 ≤ K*N^3 + N^3 := add_le_add hcount hN3
      _ = (K+1)*N^3 := by ring
      _ ≤ (K+1)*Real.sqrt N^7 := mul_le_mul_of_nonneg_left hpow (by positivity)
  apply (lt_div_iff₀ (by positivity : 0 < k+1)).2
  calc
    4 * (C / Real.sqrt N^7) * (k+1)
        ≤ 4 * (C / Real.sqrt N^7) * ((K+1) * Real.sqrt N^7) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 4*C*(K+1) := by field_simp
    _ < L*N := hscale

/-- The middle half of the empty bin has width bounded below by an
explicit multiple of `N⁻²` under the three-dimensional counting bound. -/
theorem cubic_count_gap_width {N K L k : ℝ} (hN : 1 ≤ N) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hk : 0 ≤ k) (hcount : k ≤ K * N^3) :
    L / (2*(K+1)*N^2) ≤ L*N / (k+1) / 2 := by
  have hn : 0 < N := by linarith
  have hbin : k+1 ≤ (K+1)*N^3 := by nlinarith [one_le_pow₀ (n := 3) hN]
  have hr : L / ((K+1)*N^2) ≤ L*N / (k+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      L * (k+1) ≤ L * ((K+1)*N^3) := mul_le_mul_of_nonneg_left hbin hL
      _ = L*N*((K+1)*N^2) := by ring
  calc
    L / (2*(K+1)*N^2) = L / ((K+1)*N^2) / 2 := by rw [div_div]; ring
    _ ≤ _ := div_le_div_of_nonneg_right hr (by norm_num)

/-- Given a cubic finite count of periodic frequencies and the normalized
residual proximity estimate, the composite has closed gaps above every
prescribed frequency. -/
theorem insertion_above_every_frequency {a b C K : ℝ}
    (ha : 0 < a) (hab : a < b) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (points : ℕ → Finset ℝ) (modes : ℕ → Set ℝ)
    (hcount : ∀ N : ℕ, 1 ≤ N → ((points N).card : ℝ) ≤ K * (N : ℝ)^3)
    (hclose : ∀ N : ℕ, 1 ≤ N → ∀ ω ∈ modes N, ω ∈ Set.Icc (a*N) (b*N) →
      ∃ y ∈ points N, |ω-y| ≤ C / Real.sqrt N^7) (F : ℝ) :
    ∃ (N : ℕ) (l r : ℝ), F < l ∧ a*N < l ∧ l < r ∧ r < b*N ∧
      (b-a) / (2*(K+1)*(N : ℝ)^2) ≤ r-l ∧
      r-l = ((b-a)*N) / (((points N).card : ℝ) + 1) / 2 ∧
      Disjoint (Set.Icc l r) (modes N) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max (F/a) (4*C*(K+1)/(b-a))))
  have hn : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hNat : 1 ≤ N := by exact_mod_cast hn.le
  have hm := (le_max_right _ _).trans_lt hN
  have hf := (div_lt_iff₀ ha).1 ((le_max_left _ _).trans_lt hm)
  have hscale := (div_lt_iff₀ (sub_pos.2 hab)).1 ((le_max_right _ _).trans_lt hm)
  have hgap := residual_below_count_spacing (L := b-a) hn.le hC hK (Nat.cast_nonneg (points N).card)
    (hcount N hNat) (by simpa only [mul_comm (b-a)] using hscale)
  have hwindow : a*N < b*N := mul_lt_mul_of_pos_right hab (by linarith)
  have hwidth : (b-a)*N = b*N - a*N := sub_mul _ _ _
  rw [hwidth] at hgap
  obtain ⟨l, r, hl, hr, hw, hd⟩ :=
    insertion_from_count (points N) (modes N) hwindow hgap (hclose N hNat)
  have hpos : 0 < (b*N - a*N) / (((points N).card : ℝ) + 1) / 2 := by
    apply div_pos (div_pos (sub_pos.2 hwindow) (by positivity)) (by norm_num)
  refine ⟨N, l, r, ?_, hl, by linarith, hr, ?_, ?_, hd⟩
  · exact (by simpa only [mul_comm a] using hf : F < a*N).trans hl
  · rw [hw, ← hwidth]
    exact cubic_count_gap_width hn.le hK (sub_pos.2 hab).le (by positivity) (hcount N hNat)
  · rw [hwidth]; exact hw

end

end Maxwell
