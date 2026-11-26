import Maxwell.CellModes

/-! # A uniform first-order estimate throughout a complete frequency gap -/
noncomputable section
namespace Maxwell.Fiber
open Set

set_option maxHeartbeats 1600000 in
private theorem pairBound_of_near_energy {a : ℝ} {k : Wave} {A : CellL2 →L[ℂ] CellL2}
    {z w : ℝ} {C : ℝ} (h : CellPairBound a k A (z : ℂ) C) (hC : 0 ≤ C)
    (hzw : C * |w-z| ≤ 1/2) : CellPairBound a k A (w : ℂ) (2*C) := by
  intro H E c d hc hd
  have old := h H E c d hc hd
  have heq : d - (z : ℂ) • H = d - (w : ℂ) • H + ((w-z : ℝ) : ℂ) • H := by
    rw [Complex.ofReal_sub, sub_smul]; abel
  have hres : ‖d - (z : ℂ) • H‖ ≤ ‖d - (w : ℂ) • H‖ + |w-z| * ‖H‖ := by
    rw [heq]
    simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs] using
      (norm_add_le (d - (w : ℂ) • H) (((w-z : ℝ) : ℂ) • H))
  have h₁ := old.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl ‖c - A E‖) hres) hC)
  have h₂ := mul_le_mul_of_nonneg_right hzw (norm_nonneg H)
  nlinarith only [h₁, h₂, norm_nonneg E]

/-- The magnetic/electric estimate has one constant for a compact positive
energy set and a compact momentum set. -/
theorem uniform_pairBound_on_gap {a : ℝ} (ha : 0 < a) (A : CellL2 →L[ℂ] CellL2)
    {m : ℝ} (hm : 0 < m) (hA : ∀ u, m * ‖u‖^2 ≤ (inner ℂ u (A u)).re)
    {K : Set Wave} (hK : IsCompact K) {Z : Set ℝ} (hZ : IsCompact Z) (hz : ∀ z ∈ Z, 0 < z)
    (hn : ∀ k ∈ K, ∀ z ∈ Z, NoCellMode a k A (z : ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ∈ K, ∀ z ∈ Z, CellPairBound a k A (z : ℂ) C := by
  classical
  choose C hC hb using fun z : Z => uniform_pairBound_of_noCellMode ha A
    (Complex.ofReal_ne_zero.mpr (hz _ z.property).ne') hm hA hK (fun k hk => hn k hk z z.property)
  let U (z : Z) : Set ℝ := {w | C z * |w-z| < 1/2}
  have hU (z : Z) : IsOpen (U z) := isOpen_lt (by fun_prop) continuous_const
  have hcover : Z ⊆ ⋃ z : Z, U z := by
    intro w hw
    refine mem_iUnion.mpr ⟨⟨w, hw⟩, ?_⟩
    change C ⟨w, hw⟩ * |w-w| < 1/2
    norm_num
  obtain ⟨F, hF⟩ := hZ.elim_finite_subcover U hU hcover
  have hnon (z : Z) : 0 ≤ 2*C z := by linarith [hC z]
  refine ⟨1 + ∑ z ∈ F, 2*C z, by linarith [Finset.sum_nonneg (s := F) (fun z _ => hnon z)], ?_⟩
  intro k hk w hw H E c d hc hd
  obtain ⟨q, hq, hqw⟩ := mem_iUnion₂.mp (hF hw)
  have hlocal := pairBound_of_near_energy (hb q k hk) (hC q).le
    (le_of_lt (show C q * |w-q| < 1/2 from hqw))
  apply (hlocal H E c d hc hd).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [Finset.single_le_sum (s := F) (f := fun z => 2*C z) (fun z _ => hnon z) hq]

end Maxwell.Fiber
