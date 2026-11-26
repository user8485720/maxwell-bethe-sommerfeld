import MaxwellND.Cell

/-! Compactness of the closed magnetic cell graph, uniformly in bounded wavevectors. -/

noncomputable section

namespace MaxwellND.Cell

open Filter Set
open scoped Topology BigOperators

variable {n : ℕ}

private def evaluateMagnetic (m : Lattice n) : Magnetic n →L[ℂ] MagneticMode n :=
  LinearMap.mkContinuous (⟨⟨fun u => u m, fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
    Magnetic n →ₗ[ℂ] MagneticMode n) 1
    (fun u => by simpa using lp.norm_apply_le_norm (by norm_num) u m)

/-- Truncation to the indicated finite set of magnetic Fourier modes. -/
def truncateMagnetic (s : Finset (Lattice n)) : Magnetic n →L[ℂ] Magnetic n :=
  ∑ m ∈ s, (lp.singleContinuousLinearMap ℂ (fun _ : Lattice n => MagneticMode n) 2 m).comp
    (evaluateMagnetic m)

theorem truncateMagnetic_apply (s : Finset (Lattice n)) (u : Magnetic n) (m : Lattice n) :
    truncateMagnetic s u m = if m ∈ s then u m else 0 := by
  classical
  simp only [truncateMagnetic, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply, lp.coeFn_sum, Finset.sum_apply, lp.single_apply]
  change (∑ i ∈ s, Pi.single i (u i) m) = _
  by_cases hm : m ∈ s
  · rw [if_pos hm, Finset.sum_eq_single_of_mem m hm]
    · simp
    · intro i _ hi
      exact Pi.single_eq_of_ne (Ne.symm hi) _
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro i hi
    exact Pi.single_eq_of_ne (show m ≠ i from fun h => hm (h.symm ▸ hi)) _

private theorem compact_singleMagnetic (m : Lattice n) : IsCompactOperator
    (lp.singleContinuousLinearMap ℂ (fun _ : Lattice n => MagneticMode n) 2 m) := by
  let J := lp.singleContinuousLinearMap ℂ (fun _ : Lattice n => MagneticMode n) 2 m
  apply (isCompactOperator_iff_image_closedBall_subset_compact J.toLinearMap zero_lt_one).2
  exact ⟨_, (isCompact_closedBall (0 : MagneticMode n) 1).image J.continuous, Subset.rfl⟩

theorem compact_truncateMagnetic (s : Finset (Lattice n)) :
    IsCompactOperator (truncateMagnetic s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [truncateMagnetic] using
      (isCompactOperator_zero (M₁ := Magnetic n) (M₂ := Magnetic n))
  | insert m s hm ih =>
    have h := (compact_singleMagnetic m).comp_clm (evaluateMagnetic m)
    unfold truncateMagnetic
    rw [Finset.sum_insert hm]
    exact h.add ih

private theorem sum_normSq {ι X : Type*} [NormedAddCommGroup X]
    (u : lp (fun _ : ι => X) 2) : HasSum (fun j => ‖u j‖ ^ 2) (‖u‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) u

/-- The closed graph and a lower bound on the discarded frequencies control
the square of the magnetic truncation error. -/
theorem magnetic_tail_bound {k : Symbol.Wavevector n}
    {B : Magnetic n} {D : Electric n} (hB : Closed k B) (hD : Codifferential k B D)
    (s : Finset (Lattice n)) {L : ℝ} (hL : ∀ m ∉ s, L ≤ Symbol.normSq (wave k m)) :
    L * ‖B - truncateMagnetic s B‖ ^ 2 ≤ 2 * ‖D‖ ^ 2 := by
  apply hasSum_le _ ((sum_normSq (B - truncateMagnetic s B)).mul_left L)
    ((sum_normSq D).mul_left 2)
  intro m
  rw [lp.coeFn_sub, Pi.sub_apply, truncateMagnetic_apply]
  by_cases hm : m ∈ s
  · simp [hm]
  · rw [if_neg hm, sub_zero, ← closed_energy_at hB hD]
    exact mul_le_mul_of_nonneg_right (hL m hm) (sq_nonneg _)

private theorem wave_uniform_outside_cube {k : Symbol.Wavevector n} {K R : ℝ}
    (hk : ∀ i, |k i| ≤ K) (hR : 0 ≤ R) (J : ℕ)
    (hJ : R + K ≤ 2 * Real.pi * J) {m : Lattice n} (hm : m ∉ cube n J) :
    R ^ 2 ≤ Symbol.normSq (wave k m) := by
  have hj : ∃ j, ¬ m j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ) := by
    by_contra! h
    exact hm (Fintype.mem_piFinset.2 h)
  obtain ⟨j,hj⟩ := hj
  have hj' : (J : ℤ) ≤ |m j| := by
    by_contra! h
    exact hj (Finset.mem_Icc.2 (abs_le.1 h.le))
  have hcast : (J : ℝ) ≤ |(m j : ℝ)| := by exact_mod_cast hj'
  have hmul : 2 * Real.pi * J ≤ |2 * Real.pi * (m j : ℝ)| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left hcast (by positivity)
  have htri : |2 * Real.pi * (m j : ℝ)| ≤ |wave k m j| + |k j| := by
    simpa only [wave, add_neg_cancel_right, abs_neg] using
      (abs_add_le (2 * Real.pi * (m j : ℝ) + k j) (-k j))
  have hjbound : R ≤ |wave k m j| := by linarith [hk j]
  have hsq := pow_le_pow_left₀ hR hjbound 2
  rw [sq_abs] at hsq
  exact hsq.trans (Finset.single_le_sum (f := fun i => (wave k m i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

/-- Bounded closed magnetic graphs have a common compact closure even when
the wavevector varies within a bounded box. -/
theorem compact_closure_magnetic_graphBall (K M : ℝ) (hM : 0 ≤ M) :
    IsCompact (closure {B : Magnetic n |
      ‖B‖ ≤ M ∧ ∃ (k : Symbol.Wavevector n) (D : Electric n),
        (∀ i, |k i| ≤ K) ∧ Closed k B ∧ Codifferential k B D ∧ ‖D‖ ≤ M}) := by
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  let R := (4 * M + 1) / ε
  have hR : 0 < R := by
    unfold R
    exact div_pos (by linarith) hε
  obtain ⟨J,hJ⟩ := exists_nat_gt ((R + K) / (2 * Real.pi))
  have hJ' : R + K ≤ 2 * Real.pi * J := by
    have hh := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hJ
    linarith
  let s := cube n J
  have hcompact := (compact_truncateMagnetic s).isCompact_closure_image_closedBall
    (f := (truncateMagnetic s).toLinearMap) M
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp hcompact.totallyBounded
    (ε/2) (by positivity)
  refine ⟨t, ht, ?_⟩
  rintro B ⟨hBnorm,k,D,hk,hB,hD,hDnorm⟩
  have htrunc : truncateMagnetic s B ∈
      closure ((truncateMagnetic s).toLinearMap '' Metric.closedBall 0 M) := by
    apply subset_closure
    exact ⟨B, by simpa [Metric.mem_closedBall, dist_zero_right] using hBnorm, rfl⟩
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hcover htrunc)
  obtain ⟨hxt, hdist⟩ := Set.mem_iUnion.mp hx
  have htail := magnetic_tail_bound hB hD s
    (fun m hm => wave_uniform_outside_cube hk hR.le J hJ' hm)
  have hδnorm : ‖B - truncateMagnetic s B‖ ≤ ε/2 := by
    by_contra! hc
    have ha := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hc (by positivity) (by norm_num : 2 ≠ 0))
      (sq_pos_of_pos hR)
    have hb : 2 * ‖D‖ ^ 2 ≤ 2 * M ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hDnorm 2) (by norm_num)
    have hprod : R * ε = 4 * M + 1 := by
      exact div_mul_cancel₀ _ hε.ne'
    have hscale : R ^ 2 * (ε / 2) ^ 2 = (4 * M + 1) ^ 2 / 4 := by
      rw [show R ^ 2 * (ε / 2) ^ 2 = (R * ε) ^ 2 / 4 by ring, hprod]
    nlinarith [ha, htail, hb, sq_nonneg M]
  apply Set.mem_iUnion.mpr
  refine ⟨x, Set.mem_iUnion.mpr ⟨hxt, ?_⟩⟩
  exact (dist_triangle B (truncateMagnetic s B) x).trans_lt
    (by simpa only [dist_eq_norm, add_halves] using
      add_lt_add_of_le_of_lt hδnorm (Metric.mem_ball.mp hdist))

/-- Strong convergence along a subsequence for bounded magnetic graph data
at arbitrary bounded wavevectors. -/
theorem exists_strong_subsequence_closed (K M : ℝ) (hM : 0 ≤ M)
    (k : ℕ → Symbol.Wavevector n) (B : ℕ → Magnetic n) (D : ℕ → Electric n)
    (hk : ∀ j i, |k j i| ≤ K) (hB : ∀ j, Closed (k j) (B j))
    (hD : ∀ j, Codifferential (k j) (B j) (D j))
    (hBn : ∀ j, ‖B j‖ ≤ M) (hDn : ∀ j, ‖D j‖ ≤ M) :
    ∃ b : Magnetic n, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (B ∘ φ) atTop (𝓝 b) := by
  obtain ⟨b, _, φ, hφ, hb⟩ := (compact_closure_magnetic_graphBall (n := n) K M hM).tendsto_subseq
    (fun j => subset_closure ⟨hBn j, k j, D j, hk j, hB j, hD j, hDn j⟩)
  exact ⟨b,φ,hφ,hb⟩

end MaxwellND.Cell
