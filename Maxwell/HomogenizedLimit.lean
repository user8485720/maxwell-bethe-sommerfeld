import Maxwell.CellSmoothing
import Maxwell.CellCorrectors
import Maxwell.CellWeak

/-! # Stability of Maxwell gaps under constitutive convergence by correctors -/
noncomputable section
namespace Maxwell.Fiber
open Set Filter
open scoped Topology InnerProductSpace

private theorem bounded_normalized_curls (Aₙ : ℕ → CellL2 →L[ℂ] CellL2) {M : ℝ}
    (hM : ∀ n, ‖Aₙ n‖ ≤ M) (z : ℂ) (H c E d : ℕ → CellL2)
    (hn : ∀ n, ‖H n‖ + ‖E n‖ = 1)
    (hr : Tendsto (fun n => c n - Aₙ n (E n)) atTop (𝓝 0))
    (hs : Tendsto (fun n => d n - z • H n) atTop (𝓝 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ n, ‖c n‖ ≤ B) ∧ (∀ n, ‖d n‖ ≤ B) := by
  have h₁ (n : ℕ) : ‖H n‖ ≤ 1 := by linarith [hn n, norm_nonneg (E n)]
  have h₂ (n : ℕ) : ‖E n‖ ≤ 1 := by linarith [hn n, norm_nonneg (H n)]
  have hM' : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨B, hB, hb⟩ := bound_of_residual c (fun n => Aₙ n (E n)) (M := M)
    (fun n => ((Aₙ n).le_opNorm _).trans (by
      simpa only [mul_one] using (mul_le_mul (hM n) (h₂ n) (norm_nonneg _) hM'))) hr
  obtain ⟨D, _, hd⟩ := bound_of_residual d (fun n => z • H n) (M := ‖z‖)
    (fun n => by rw [norm_smul]; simpa only [mul_one] using mul_le_mul_of_nonneg_left (h₁ n) (norm_nonneg z)) hs
  exact ⟨max B D, hB.trans (le_max_left _ _), fun n => (hb n).trans (le_max_left _ _),
    fun n => (hd n).trans (le_max_right _ _)⟩

private theorem magnetic_limit_ne_zero {a : ℝ} {k : Wave} {z : ℂ}
    (Aₙ : ℕ → CellL2 →L[ℂ] CellL2) {m : ℝ} (hm : 0 < m)
    (hA : ∀ n w, m * ‖w‖^2 ≤ (inner ℂ w (Aₙ n w)).re)
    (H c E d : ℕ → CellL2) {u : CellL2}
    (hH : ∀ n, CellCurl a k (H n) (c n)) (hE : ∀ n, CellCurl a k (E n) (d n))
    (hn : ∀ n, ‖H n‖ + ‖E n‖ = 1) (hu : Tendsto H atTop (𝓝 u))
    (hr : Tendsto (fun n => c n - Aₙ n (E n)) atTop (𝓝 0))
    (hs : Tendsto (fun n => d n - z • H n) atTop (𝓝 0)) : u ≠ 0 := by
  rintro rfl
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [smul_zero, sub_add_cancel, zero_add] using hs.add (hu.const_smul z)
  have hnE : Tendsto (fun n => ‖E n‖) atTop (𝓝 1) := by
    have he (n : ℕ) : ‖E n‖ = 1 - ‖H n‖ := by linarith [hn n]
    simpa only [he, norm_zero, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hu.norm
  have hle (n : ℕ) : m * ‖E n‖^2 ≤ ‖d n‖ + ‖c n - Aₙ n (E n)‖ := by
    have h₁ : ‖H n‖ ≤ 1 := by linarith [hn n, norm_nonneg (E n)]
    have h₂ : ‖E n‖ ≤ 1 := by linarith [hn n, norm_nonneg (H n)]
    have heq : inner ℂ (E n) (Aₙ n (E n)) =
        inner ℂ (d n) (H n) - inner ℂ (E n) (c n - Aₙ n (E n)) := by
      rw [(hE n).green (hH n), inner_sub_right, sub_sub_cancel]
    apply (hA n _).trans
    rw [heq, Complex.sub_re]
    have e₁ := (Complex.re_le_norm _).trans (norm_inner_le_norm (d n) (H n))
    have e₂ := (Complex.abs_re_le_norm (inner ℂ (E n) (c n - Aₙ n (E n)))).trans
      (norm_inner_le_norm (E n) (c n - Aₙ n (E n)))
    have H₁ := mul_le_of_le_one_right (norm_nonneg (d n)) h₁
    have H₂ := mul_le_of_le_one_left (norm_nonneg (c n - Aₙ n (E n))) h₂
    linarith [(abs_le.mp e₂).1]
  have hval := le_of_tendsto_of_tendsto' ((hnE.pow 2).const_mul m) (hd.norm.add hr.norm) hle
  simp only [one_pow, mul_one, norm_zero, add_zero] at hval
  exact hm.not_ge hval


/-- Electric and flux correctors preserve spectral exclusion on simultaneous
compact momentum and positive energy sets, even for oscillating coefficients
whose multiplication operators need not converge strongly. -/
theorem eventually_noCellMode_of_correctors {a : ℝ} (ha : 0 < a)
    (Aₙ : ℕ → CellL2 →L[ℂ] CellL2) (A : CellL2 →L[ℂ] CellL2)
    {m M : ℝ} (hm : 0 < m) (hM : ∀ n, ‖Aₙ n‖ ≤ M)
    (hco : ∀ n w, m * ‖w‖^2 ≤ (inner ℂ w (Aₙ n w)).re)
    (hsa : ∀ n, IsSelfAdjoint (Aₙ n)) (hsA : IsSelfAdjoint A)
    {K : Set Wave} (hK : IsCompact K) {Z : Set ℝ} (hZ : IsCompact Z)
    (hz : ∀ z ∈ Z, 0 < z) (hcorr : ∀ k ∈ K, HasCellCorrectors a k Aₙ A)
    (h : ∀ k ∈ K, ∀ z ∈ Z, NoCellMode a k A (z : ℂ)) :
    ∀ᶠ n : ℕ in atTop, ∀ k ∈ K, ∀ z ∈ Z, NoCellMode a k (Aₙ n) (z : ℂ) := by
  apply eventually_noCellMode_of_no_approximate_pairs Aₙ hK hZ
  intro k hk z hz' ι hι H c E d hH hE hn hr hs
  have henergy : (z : ℂ) ≠ 0 := by exact_mod_cast (hz _ hz').ne'
  have h₁ (n : ℕ) : ‖H n‖ ≤ 1 := by linarith [hn n, norm_nonneg (E n)]
  have h₂ (n : ℕ) : ‖E n‖ ≤ 1 := by linarith [hn n, norm_nonneg (H n)]
  obtain ⟨B, hB, hb, hd⟩ := bounded_normalized_curls (Aₙ ∘ ι) (fun n => hM (ι n))
    (z : ℂ) H c E d hn hr hs
  obtain ⟨S, hS, hmem⟩ := uniform_projection_ball ha k H c hH h₁ hB hb
  obtain ⟨u, _, φ, hφ, hu₀⟩ := hS.tendsto_subseq hmem
  have hu : Tendsto (H ∘ φ) atTop (𝓝 u) := by
    have e := hu₀.add ((curlFree_tendsto H E d henergy hE hs).comp hφ.tendsto_atTop)
    simpa only [Function.comp_apply, Submodule.starProjection_orthogonal_val, sub_add_cancel, add_zero] using e
  have hnu : u ≠ 0 := magnetic_limit_ne_zero (Aₙ ∘ ι ∘ φ) hm (fun n => hco _)
    (H ∘ φ) (c ∘ φ) (E ∘ φ) (d ∘ φ) (fun n => hH _) (fun n => hE _) (fun n => hn _)
    hu (hr.comp hφ.tendsto_atTop) (hs.comp hφ.tendsto_atTop)
  obtain ⟨e, ψ, hψ, he⟩ := exists_weak_subsequence_cellL2 (E ∘ φ) 1 (fun n => h₂ _)
  obtain ⟨f, σ, hσ, hf⟩ := exists_weak_subsequence_cellL2 (c ∘ φ ∘ ψ) B (fun n => hb _)
  let τ : ℕ → ℕ := φ ∘ ψ ∘ σ
  have ht : Tendsto τ atTop atTop := hφ.tendsto_atTop.comp (hψ.tendsto_atTop.comp hσ.tendsto_atTop)
  have hu' : Tendsto (H ∘ τ) atTop (𝓝 u) := hu.comp (hψ.tendsto_atTop.comp hσ.tendsto_atTop)
  have he' (w : CellL2) : Tendsto (fun n => inner ℂ w (E (τ n))) atTop (𝓝 (inner ℂ w e)) :=
    (he w).comp hσ.tendsto_atTop
  have hr' := hr.comp ht
  have hflux : f = A e := constitutive_limit_of_cellCorrectors (Aₙ ∘ ι ∘ τ) A
    (fun n => hsa _) hsA (H ∘ τ) (E ∘ τ) (c ∘ τ) (d ∘ τ) (fun n => hH _) (fun n => hE _)
    (fun n => h₂ _) (fun n => hd _) hr' he' hf ((hcorr k hk).comp (hι.comp ht))
  have hw {s : ℕ → CellL2} {v : CellL2} (hh : Tendsto s atTop (𝓝 v)) (w : CellL2) :
      Tendsto (fun n => inner ℂ w (s n)) atTop (𝓝 (inner ℂ w v)) :=
    ((innerSL ℂ w).continuous.tendsto v).comp hh
  have hd' : Tendsto (d ∘ τ) atTop (𝓝 ((z : ℂ) • u)) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using (hs.comp ht).add (hu'.const_smul (z : ℂ))
  have hfirst : CellCurl a k u f := CellCurl.of_weak_tendsto (fun n => hH (τ n)) (hw hu') hf
  have hsecond : CellCurl a k e ((z : ℂ) • u) :=
    CellCurl.of_weak_tendsto (fun n => hE (τ n)) he' (hw hd')
  exact hnu (h k hk z hz' u e (hflux ▸ hfirst) hsecond).1

end Maxwell.Fiber
