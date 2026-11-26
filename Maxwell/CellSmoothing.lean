import Maxwell.CellLimit

/-! # Stability of cell mode exclusion on compact intervals -/

noncomputable section
namespace Maxwell.Fiber

open Set Filter
open scoped Topology InnerProductSpace

private theorem normalized_of_cellMode {a : ℝ} {k : Wave} {A : CellL2 →L[ℂ] CellL2}
    {z : ℂ} (h : ¬ NoCellMode a k A z) :
    ∃ H E : CellL2, ‖H‖ + ‖E‖ = 1 ∧ CellCurl a k H (A E) ∧ CellCurl a k E (z • H) := by
  classical
  simp only [NoCellMode, not_forall] at h
  obtain ⟨H, E, hH, hE, hn⟩ := h
  have hpositive : 0 < ‖H‖ + ‖E‖ := by
    by_contra! hle
    exact hn ⟨norm_eq_zero.mp (by linarith [norm_nonneg H, norm_nonneg E]),
      norm_eq_zero.mp (by linarith [norm_nonneg H, norm_nonneg E])⟩
  let r : ℝ := (‖H‖ + ‖E‖)⁻¹
  have hr : 0 < r := inv_pos.mpr hpositive
  refine ⟨(r : ℂ) • H, (r : ℂ) • E, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, ← mul_add]
    exact inv_mul_cancel₀ hpositive.ne'
  · simpa only [map_smul] using hH.smul (r : ℂ)
  · simpa only [smul_comm (r : ℂ) z H] using hE.smul (r : ℂ)

/-- Compactness in momentum and energy reduces simultaneous exclusion to a
fixed-parameter test on normalized approximate pairs along subsequences. -/
theorem eventually_noCellMode_of_no_approximate_pairs {a : ℝ}
    (Aₙ : ℕ → CellL2 →L[ℂ] CellL2) {K : Set Wave} (hK : IsCompact K)
    {Z : Set ℝ} (hZ : IsCompact Z)
    (hlim : ∀ k ∈ K, ∀ z ∈ Z, ∀ ι : ℕ → ℕ, Tendsto ι atTop atTop →
      ∀ H c E d : ℕ → CellL2, (∀ n, CellCurl a k (H n) (c n)) →
      (∀ n, CellCurl a k (E n) (d n)) → (∀ n, ‖H n‖ + ‖E n‖ = 1) →
      Tendsto (fun n => c n - Aₙ (ι n) (E n)) atTop (𝓝 0) →
      Tendsto (fun n => d n - (z : ℂ) • H n) atTop (𝓝 0) → False) :
    ∀ᶠ n : ℕ in atTop, ∀ k ∈ K, ∀ z ∈ Z, NoCellMode a k (Aₙ n) (z : ℂ) := by
  classical
  by_contra hn
  rw [not_eventually] at hn
  have hbad : ∃ᶠ n : ℕ in atTop, ∃ k ∈ K, ∃ z ∈ Z, ¬ NoCellMode a k (Aₙ n) (z : ℂ) :=
    hn.mono fun n h => by
      push_neg at h
      exact h
  obtain ⟨φ, hφ, hφbad⟩ := extraction_of_frequently_atTop hbad
  choose kn hkn zn hzn hmode using hφbad
  choose H E hnorm hH hE using fun n => normalized_of_cellMode (hmode n)
  let pseq (n : ℕ) := (kn n, zn n)
  obtain ⟨p, hp, ψ, hψ, hpseq⟩ := (hK.prod hZ).tendsto_subseq
    (x := pseq) (fun n => ⟨hkn n, hzn n⟩)
  let ι : ℕ → ℕ := φ ∘ ψ
  have hι : Tendsto ι atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  let Hs : ℕ → CellL2 := H ∘ ψ
  let Es : ℕ → CellL2 := E ∘ ψ
  let ks : ℕ → Wave := kn ∘ ψ
  let zs : ℕ → ℂ := fun n => (zn (ψ n) : ℂ)
  have hks : Tendsto ks atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hpseq
  have hzs : Tendsto zs atTop (𝓝 (p.2 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto p.2).comp ((continuous_snd.tendsto p).comp hpseq)
  have hnormH (n : ℕ) : ‖Hs n‖ ≤ 1 := by
    change ‖H (ψ n)‖ ≤ 1
    linarith [hnorm (ψ n), norm_nonneg (E (ψ n))]
  have hnormE (n : ℕ) : ‖Es n‖ ≤ 1 := by
    change ‖E (ψ n)‖ ≤ 1
    linarith [hnorm (ψ n), norm_nonneg (H (ψ n))]
  let c (n : ℕ) := Aₙ (ι n) (Es n) + curlShift (p.1 - ks n) (Hs n)
  let d (n : ℕ) := zs n • Hs n + curlShift (p.1 - ks n) (Es n)
  have hcH (n : ℕ) : CellCurl a p.1 (Hs n) (c n) := cellCurl_add_shift p.1 (hH (ψ n))
  have hcE (n : ℕ) : CellCurl a p.1 (Es n) (d n) := cellCurl_add_shift p.1 (hE (ψ n))
  have hr : Tendsto (fun n => c n - Aₙ (ι n) (Es n)) atTop (𝓝 0) := by
    simpa only [c, add_sub_cancel_left] using tendsto_curlShift_of_bounded ks hks Hs hnormH
  have hsmul : Tendsto (fun n => (zs n - (p.2 : ℂ)) • Hs n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have hdiff : Tendsto (fun n => ‖zs n - (p.2 : ℂ)‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        (hzs.sub (tendsto_const_nhds (x := (p.2 : ℂ)))).norm
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hdiff
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hnormH n)
  have hs : Tendsto (fun n => d n - (p.2 : ℂ) • Hs n) atTop (𝓝 0) := by
    have heq (n : ℕ) : d n - (p.2 : ℂ) • Hs n =
        (zs n - (p.2 : ℂ)) • Hs n + curlShift (p.1 - ks n) (Es n) := by
      dsimp only [d]
      rw [sub_smul]
      abel
    simpa only [heq, add_zero] using hsmul.add (tendsto_curlShift_of_bounded ks hks Es hnormE)
  exact hlim p.1 hp.1 p.2 hp.2 ι hι Hs c Es d hcH hcE (fun n => hnorm (ψ n)) hr hs

/-- Strong convergence of uniformly elliptic, bounded cell materials preserves
exclusion of exact Maxwell modes uniformly on compact momentum and positive
energy sets. -/
theorem eventually_noCellMode_on_compact {a : ℝ} (ha : 0 < a)
    (Aₙ : ℕ → CellL2 →L[ℂ] CellL2) (A : CellL2 →L[ℂ] CellL2)
    {m M : ℝ} (hm : 0 < m) (hM : ∀ n, ‖Aₙ n‖ ≤ M)
    (hcₙ : ∀ n v, m * ‖v‖ ^ 2 ≤ (inner ℂ v (Aₙ n v)).re)
    (hc : ∀ v, m * ‖v‖ ^ 2 ≤ (inner ℂ v (A v)).re)
    (hA : ∀ v, Tendsto (fun n => Aₙ n v) atTop (𝓝 (A v)))
    {K : Set Wave} (hK : IsCompact K) {Z : Set ℝ} (hZ : IsCompact Z)
    (hpos : ∀ z ∈ Z, 0 < z)
    (h : ∀ k ∈ K, ∀ z ∈ Z, NoCellMode a k A (z : ℂ)) :
    ∀ᶠ n : ℕ in atTop, ∀ k ∈ K, ∀ z ∈ Z, NoCellMode a k (Aₙ n) (z : ℂ) := by
  apply eventually_noCellMode_of_no_approximate_pairs Aₙ hK hZ
  intro k hk z hz ι hι H c E d hH hE hn hr hs
  have henergy : (z : ℂ) ≠ 0 := by exact_mod_cast (hpos _ hz).ne'
  obtain ⟨u, v, huv, hu, hv⟩ := exact_pair_of_approximate ha k henergy (Aₙ ∘ ι) A hm
    (fun n => hM (ι n)) (fun n => hcₙ (ι n)) hc (fun v => (hA v).comp hι)
    H c E d hH hE hn hr hs
  obtain ⟨rfl, rfl⟩ := h k hk z hz u v hu hv
  norm_num at huv

end Maxwell.Fiber
