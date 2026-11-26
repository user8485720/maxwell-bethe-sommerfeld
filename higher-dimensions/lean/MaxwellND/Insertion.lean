import Maxwell.Insertion

/-!
# Dimension-parametric insertion from localized spectral proximity

The localization recurrence and window pigeonhole argument apply in every positive
dimension. The spectral analysis supplies the recurrence and the finite comparison set.
-/

namespace MaxwellND

/-- After \(2d\) steps at collar scale \(N^{-1/2}\), the interior mass is bounded
by a constant times \(N^{-d}\). One cutoff derivative costs \(\sqrt N\). -/
theorem collar_mass_and_residual (d : ℕ) (mass : ℕ → ℝ) {N C D res : ℝ}
    (hN : 0 < N) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hstep : ∀ j < 2*d, mass j ≤ (C / Real.sqrt N) * mass (j+1))
    (houter : mass (2*d) ≤ 1) (hres : res ≤ D * Real.sqrt N * mass 0) :
    mass 0 ≤ C^(2*d) / N^d ∧
    res ≤ (D * C^(2*d)) * Real.sqrt N / N^d := by
  have hq : 0 ≤ C / Real.sqrt N := by positivity
  have hpow : Real.sqrt N ^ (2*d) = N^d := by
    rw [pow_mul, Real.sq_sqrt hN.le]
  have hmass := Maxwell.nested_cutoff_bound mass hq (2*d) hstep
  have hinner : mass 0 ≤ C^(2*d) / N^d := by
    have h := hmass.trans (mul_le_mul_of_nonneg_left houter (pow_nonneg hq _))
    simpa only [mul_one, div_pow, hpow] using h
  refine ⟨hinner, hres.trans ?_⟩
  calc
    D * Real.sqrt N * mass 0 ≤ D * Real.sqrt N * (C^(2*d) / N^d) :=
      mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = (D * C^(2*d)) * Real.sqrt N / N^d := by ring

/-- A lattice ball with finitely many polarizations has an explicit polynomial
count. An injective labeling of comparison points transfers this estimate. -/
theorem count_of_fourier_labels {X : Type*} (d k p : ℕ)
    (points : Finset X) (vectors : Finset (Fin d → ℤ))
    (henergy : ∀ m ∈ vectors, ∑ i, (m i)^2 ≤ (k : ℤ)^2)
    (label : {x // x ∈ points} → {m // m ∈ vectors} × Fin p)
    (hinj : Function.Injective label) :
    points.card ≤ (2*k+1)^d * p := by
  classical
  have h := Fintype.card_le_of_injective label hinj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right p (Maxwell.fourier_lattice_count d k vectors henergy))

private theorem card_plus_one_le (d : ℕ) {N K k : ℝ}
    (hN : 1 ≤ N) (hcount : k ≤ K * N^d) : k+1 ≤ (K+1)*N^d := by
  calc
    k+1 ≤ K*N^d + N^d := add_le_add hcount (one_le_pow₀ hN)
    _ = (K+1)*N^d := by ring

/-- The total residual radius times the number of bins is at most a constant
times \(\sqrt N\), while the seed window grows linearly with \(N\). -/
theorem residual_below_spacing (d : ℕ) {N C K L k : ℝ}
    (hN : 0 < N) (hC : 0 ≤ C) (hk : 0 ≤ k)
    (hbin : k+1 ≤ (K+1)*N^d) (hscale : 4*C*(K+1) < L * Real.sqrt N) :
    4 * (C * Real.sqrt N / N^d) < L*N / (k+1) := by
  have hs := Real.sqrt_pos.2 hN
  apply (lt_div_iff₀ (by positivity : 0 < k+1)).2
  calc
    4 * (C * Real.sqrt N / N^d) * (k+1)
        ≤ 4 * (C * Real.sqrt N / N^d) * ((K+1)*N^d) :=
          mul_le_mul_of_nonneg_left hbin (by positivity)
    _ = (4*C*(K+1)) * Real.sqrt N := by field_simp
    _ < (L * Real.sqrt N) * Real.sqrt N := mul_lt_mul_of_pos_right hscale hs
    _ = L*N := by rw [mul_assoc, ← sq, Real.sq_sqrt hN.le]

/-- With at most \(KN^{d+1}\) points, the middle half-bin has length bounded
below by a constant times \(N^{-d}\). -/
theorem middle_bin_width (d : ℕ) {N K L k : ℝ}
    (hN : 0 < N) (hK : 0 ≤ K) (hL : 0 ≤ L) (hk : 0 ≤ k)
    (hbin : k+1 ≤ (K+1)*N^(d+1)) :
    L / (2*(K+1)*N^d) ≤ L*N / (k+1) / 2 := by
  have hr : L / ((K+1)*N^d) ≤ L*N / (k+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      L * (k+1) ≤ L*((K+1)*N^(d+1)) := mul_le_mul_of_nonneg_left hbin hL
      _ = L*N*((K+1)*N^d) := by rw [pow_succ]; ring
  calc
    L / (2*(K+1)*N^d) = L / ((K+1)*N^d) / 2 := by rw [div_div]; ring
    _ ≤ _ := div_le_div_of_nonneg_right hr (by norm_num)

/-- In positive dimension \(d\), the actual finite comparison set and an
\(O(N^{1/2-d})\) proximity estimate yield closed frequency gaps of size at
least a constant times \(N^{1-d}\) above every prescribed frequency. A single
lower bound \(N_0\) accommodates estimates proved only for large compression. -/
theorem insertion_above_every_frequency {d N₀ : ℕ} (hd : 0 < d) {a b C K : ℝ}
    (ha : 0 < a) (hab : a < b) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (points : ℕ → Finset ℝ) (modes : ℕ → Set ℝ)
    (hcount : ∀ N : ℕ, N₀ ≤ N → ((points N).card : ℝ) ≤ K * (N : ℝ)^d)
    (hclose : ∀ N : ℕ, N₀ ≤ N → ∀ ω ∈ modes N, ω ∈ Set.Icc (a*N) (b*N) →
      ∃ y ∈ points N, |ω-y| ≤ C * Real.sqrt N / (N : ℝ)^d) (F : ℝ) :
    ∃ (N : ℕ) (l r : ℝ), N₀ ≤ N ∧ F < l ∧ a*N < l ∧ l < r ∧ r < b*N ∧
      (b-a) / (2*(K+1)*(N : ℝ)^(d-1)) ≤ r-l ∧
      r-l = ((b-a)*N) / (((points N).card : ℝ) + 1) / 2 ∧
      Disjoint (Set.Icc l r) (modes N) := by
  let S : ℝ := 4*C*(K+1)/(b-a)
  have hS : 0 ≤ S := div_nonneg (by positivity) (sub_nonneg.2 hab.le)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max 1 (N₀ : ℝ)) (max (F/a) (S^2)))
  have hleft := (le_max_left _ _).trans_lt hN
  have hright := (le_max_right _ _).trans_lt hN
  have hn : (1 : ℝ) < N := (le_max_left _ _).trans_lt hleft
  have hnpos : (0 : ℝ) < N := by linarith
  have hNat : N₀ ≤ N := by exact_mod_cast ((le_max_right _ _).trans_lt hleft).le
  have hf := (div_lt_iff₀ ha).1 ((le_max_left _ _).trans_lt hright)
  have hsqrt : S < Real.sqrt N := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg S) ((le_max_right _ _).trans_lt hright)
    rwa [Real.sqrt_sq hS] at h
  have hscale : 4*C*(K+1) < (b-a)*Real.sqrt N := by
    simpa only [mul_comm (b-a)] using (div_lt_iff₀ (sub_pos.2 hab)).1 hsqrt
  have hbin := card_plus_one_le d hn.le (hcount N hNat)
  have hgap := residual_below_spacing d hnpos hC
    (Nat.cast_nonneg (points N).card) hbin hscale
  have hwindow : a*N < b*N := mul_lt_mul_of_pos_right hab hnpos
  have hwidth : (b-a)*N = b*N - a*N := sub_mul _ _ _
  rw [hwidth] at hgap
  obtain ⟨l, r, hl, hr, hw, hdisjoint⟩ :=
    Maxwell.insertion_from_count (points N) (modes N) hwindow hgap (hclose N hNat)
  have hpos : 0 < (b*N - a*N) / (((points N).card : ℝ) + 1) / 2 := by
    apply div_pos (div_pos (sub_pos.2 hwindow) (by positivity)) (by norm_num)
  refine ⟨N, l, r, hNat, ?_, hl, by linarith, hr, ?_, ?_, hdisjoint⟩
  · exact (by simpa only [mul_comm a] using hf : F < a*N).trans hl
  · rw [hw, ← hwidth]
    have hdim : d-1+1 = d := by omega
    exact middle_bin_width (d-1) hnpos hK (sub_pos.2 hab).le (by positivity)
      (by rwa [hdim])
  · rw [hwidth]; exact hw

end MaxwellND
