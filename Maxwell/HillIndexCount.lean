import Maxwell.BandBounds
import Maxwell.HillFiber

/-! # Counting low eigenlevels of a long Hill cell

Restriction to the finite comparison interval of Fourier modes is injective on
a span of low ordered eigenvectors. Vanishing on the comparison interval would
give kinetic energy at least four, contradicting a Schrödinger energy of at
most three with a potential of norm less than one.
-/

noncomputable section

namespace Maxwell.Hill

open scoped InnerProductSpace ComplexConjugate

private theorem norm_sq_sum (u : FourierL2) :
    HasSum (fun n => ‖u n‖ ^ 2) (‖u‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) u

private theorem zero_of_window_modes_zero {a k : ℝ} {W : FourierL2 →L[ℂ] FourierL2}
    {u f : FourierL2} (h : ShiftedSchrodinger a k 0 W u f)
    (hupper : (inner ℂ u f).re ≤ 3 * ‖u‖ ^ 2) (hW : ‖W‖ < 1)
    (modes : Finset ℤ) (hkin : ∀ n ∉ modes, 4 ≤ modeEnergy a k n)
    (hzero : ∀ n ∈ modes, u n = 0) : u = 0 := by
  let v := f - W u
  have hsum : HasSum (fun n : ℤ => (inner ℂ (u n) (v n)).re) (inner ℂ u v).re :=
    Complex.reCLM.hasSum (lp.hasSum_inner u v)
  have hfree : 4 * ‖u‖ ^ 2 ≤ (inner ℂ u v).re := by
    apply hasSum_le _ ((norm_sq_sum u).mul_left 4) hsum
    intro n
    by_cases hn : n ∈ modes
    · simp [hzero n hn]
    · have hv : v n = (modeEnergy a k n : ℂ) • u n := by
        change f n - W u n = _
        rw [← h n, zero_add, add_sub_cancel_right, smul_eq_mul]
      rw [hv, inner_smul_right, Complex.re_ofReal_mul,
        show (inner ℂ (u n) (u n)).re = ‖u n‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) (u n)]
      exact mul_le_mul_of_nonneg_right (hkin n hn) (sq_nonneg _)
  have hWV : -(inner ℂ u (W u)).re ≤ ‖W‖ * ‖u‖ ^ 2 := by
    calc
      _ ≤ ‖inner ℂ u (W u)‖ := by
        simpa only [Complex.neg_re, norm_neg] using Complex.re_le_norm (-(inner ℂ u (W u)))
      _ ≤ ‖u‖ * ‖W u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖W‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (W.le_opNorm u) (norm_nonneg _)
      _ = _ := by ring
  change 4 * ‖u‖ ^ 2 ≤ (inner ℂ u (f - W u)).re at hfree
  rw [inner_sub_right, Complex.sub_re] at hfree
  by_contra hu
  have hp : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  linarith [mul_lt_mul_of_pos_right hW hp]

/-- The number of ordered Fourier Hill eigenvalues at or below three is at
most `P + 3`, uniformly in the Bloch phase, for an integer period `P`. -/
theorem index_lt_period_add_three_of_level_le_three {P : ℕ} (hP : 0 < P)
    {k v : ℝ} (hk : |(P : ℝ) * k| ≤ Real.pi) (hv : v ≤ 1 / 100)
    (W : FourierL2 →L[ℂ] FourierL2) (hW : ‖W‖ ≤ 4 * v)
    (B : HilbertBasis ℕ ℂ FourierL2) (μ : ℕ → ℝ) (hμ : Monotone μ)
    (hEig : ∀ i, FourierEigen (2 * Real.pi / (P : ℝ)) k W (μ i) (B i))
    {j : ℕ} (hj : μ j ≤ 3) : j < P + 3 := by
  classical
  let a := 2 * Real.pi / (P : ℝ)
  let modes := bandModeWindow P
  have hP' : 0 < (P : ℝ) := by exact_mod_cast hP
  have hkin (n : ℤ) (hn : n ∉ modes) : 4 ≤ modeEnergy a k n := by
    apply le_of_lt
    apply lt_of_not_ge
    intro h
    apply hn
    apply mem_bandModeWindow_of_le_four hP hk n
    convert h using 1
    unfold modeEnergy a
    congr 1
    field_simp
  let H := fun i : Fin (j + 1) => B i
  have hH : Orthonormal ℂ H := B.orthonormal.comp Fin.val Fin.val_injective
  let U : (Fin (j + 1) → ℂ) →ₗ[ℂ] FourierL2 :=
    { toFun := fun b => ∑ i, b i • H i
      map_add' := fun b c => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun z b => by
        simp only [Pi.smul_apply, RingHom.id_apply, ← Finset.smul_sum, smul_assoc] }
  let restrict : FourierL2 →ₗ[ℂ] (↥modes → ℂ) :=
    { toFun := fun u n => u n.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective (restrict.comp U) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro b hb
    let t (i : Fin (j + 1)) := b i * (μ i : ℂ)
    let u := U b
    let f := U t
    have hshift : ShiftedSchrodinger a k 0 W u f := by
      intro n
      change ((0 + modeEnergy a k n : ℝ) : ℂ) * (∑ i, b i • H i) n +
        W (∑ i, b i • H i) n = (∑ i, t i • H i) n
      simp only [map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have he := hEig (i : ℕ) n
      change ((0 + modeEnergy a k n : ℝ) : ℂ) * H i n + W (H i) n = (μ i : ℂ) * H i n at he
      dsimp [t]
      linear_combination b i * he
    have hnorm : ‖u‖ ^ 2 = ∑ i, ‖b i‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      change (inner ℂ (∑ i, b i • H i) (∑ i, b i • H i)).re = _
      rw [hH.inner_sum b b Finset.univ, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]
    have hupper : (inner ℂ u f).re ≤ 3 * ‖u‖ ^ 2 := by
      change (inner ℂ (∑ i, b i • H i) (∑ i, t i • H i)).re ≤ _
      rw [hH.inner_sum b t Finset.univ, hnorm, Finset.mul_sum, Complex.re_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [show conj (b i) * t i = ((μ i * Complex.normSq (b i) : ℝ) : ℂ) by
        simp only [t, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
        ring, Complex.ofReal_re, ← Complex.sq_norm]
      exact mul_le_mul_of_nonneg_right ((hμ (Nat.le_of_lt_succ i.isLt)).trans hj) (sq_nonneg _)
    have hzero (n : ℤ) (hn : n ∈ modes) : u n = 0 :=
      congrFun hb (⟨n, hn⟩ : ↥modes)
    have hu : u = 0 := zero_of_window_modes_zero hshift hupper (by linarith)
      modes hkin hzero
    funext i
    have hi : ‖b i‖ ^ 2 ≤ ∑ l, ‖b l‖ ^ 2 :=
      Finset.single_le_sum (fun l _ => sq_nonneg ‖b l‖) (Finset.mem_univ i)
    rw [← hnorm, hu] at hi
    simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hi
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (b i)])
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, Fintype.card_coe] at hdim
  exact Nat.lt_of_succ_le (hdim.trans (card_bandModeWindow_le P))

end Maxwell.Hill
