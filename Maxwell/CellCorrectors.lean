import Maxwell.FiberModes

/-! # Weak constitutive limits from cell correctors -/

noncomputable section
namespace Maxwell.Fiber

open Filter
open scoped Topology InnerProductSpace

/-- For each single Fourier mode, an electric correction lies in the curl kernel.
The remaining flux correction is a curl of a potential that tends to zero. -/
def HasCellCorrectors (a : ℝ) (k : Wave) (Aₙ : ℕ → CellL2 →L[ℂ] CellL2)
    (A : CellL2 →L[ℂ] CellL2) : Prop :=
  ∀ q : Lattice, ∀ v : Polarization,
    let w : CellL2 := lp.single 2 q v
    ∃ G ψ C : ℕ → CellL2,
      (∀ n, CellCurl a k (G n) 0) ∧ (∃ B : ℝ, ∀ n, ‖G n‖ ≤ B) ∧
      (∀ n, CellCurl a k (ψ n) (C n)) ∧ Tendsto ψ atTop (𝓝 0) ∧
      Tendsto (fun n => Aₙ n (w + G n) - A w - C n) atTop (𝓝 0)

/-- Correctors restrict to every sequence of material indices tending to infinity. -/
theorem HasCellCorrectors.comp {a : ℝ} {k : Wave}
    {Aₙ : ℕ → CellL2 →L[ℂ] CellL2} {A : CellL2 →L[ℂ] CellL2}
    (h : HasCellCorrectors a k Aₙ A) {ι : ℕ → ℕ} (hι : Tendsto ι atTop atTop) :
    HasCellCorrectors a k (Aₙ ∘ ι) A := by
  intro q v
  obtain ⟨G, ψ, C, hG, ⟨B, hB⟩, hψ, hsmall, hs⟩ := h q v
  exact ⟨G ∘ ι, ψ ∘ ι, C ∘ ι, fun n => hG (ι n), ⟨B, fun n => hB (ι n)⟩,
    fun n => hψ (ι n), hsmall.comp hι, hs.comp hι⟩

private theorem inner_tendsto_zero_of_bounded_left (u v : ℕ → CellL2) {B : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ B) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n => inner ℂ (u n) (v n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  have hsmall : Tendsto (fun n => B * ‖v n‖) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using hv.norm.const_mul B
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hu n) (norm_nonneg _))) hsmall

private theorem inner_tendsto_zero_of_bounded_right (u v : ℕ → CellL2) {B : ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hv : ∀ n, ‖v n‖ ≤ B) :
    Tendsto (fun n => inner ℂ (u n) (v n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  have hsmall : Tendsto (fun n => ‖u n‖ * B) atTop (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using hu.norm.mul_const B
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hv n) (norm_nonneg _))) hsmall

/-- Test the constitutive defect against a corrected electric field. Green's
identity removes the curl-free correction and transfers the flux curl onto the
actual electric field. -/
private theorem corrected_pairing_tendsto {a : ℝ} {k : Wave}
    (Aₙ : ℕ → CellL2 →L[ℂ] CellL2) (A : CellL2 →L[ℂ] CellL2)
    (hAₙ : ∀ n, IsSelfAdjoint (Aₙ n))
    (H E c d : ℕ → CellL2) (hH : ∀ n, CellCurl a k (H n) (c n))
    (hE : ∀ n, CellCurl a k (E n) (d n))
    {BE BD : ℝ} (hbE : ∀ n, ‖E n‖ ≤ BE) (hbD : ∀ n, ‖d n‖ ≤ BD)
    (hr : Tendsto (fun n => c n - Aₙ n (E n)) atTop (𝓝 0))
    (w : CellL2) (G ψ C : ℕ → CellL2)
    (hG : ∀ n, CellCurl a k (G n) 0) {BG : ℝ} (hbG : ∀ n, ‖G n‖ ≤ BG)
    (hψ : ∀ n, CellCurl a k (ψ n) (C n)) (hsmall : Tendsto ψ atTop (𝓝 0))
    (hs : Tendsto (fun n => Aₙ n (w + G n) - A w - C n) atTop (𝓝 0)) :
    Tendsto (fun n => inner ℂ w (c n) - inner ℂ (A w) (E n)) atTop (𝓝 0) := by
  let r (n : ℕ) := c n - Aₙ n (E n)
  let s (n : ℕ) := Aₙ n (w + G n) - A w - C n
  have hnorm (n : ℕ) : ‖w + G n‖ ≤ ‖w‖ + BG :=
    (norm_add_le _ _).trans (add_le_add_right (hbG n) _)
  have h1 := inner_tendsto_zero_of_bounded_left (fun n => w + G n) r hnorm hr
  have h2 := inner_tendsto_zero_of_bounded_right s E hs hbE
  have h3 := inner_tendsto_zero_of_bounded_right ψ d hsmall hbD
  have heq (n : ℕ) : inner ℂ w (c n) - inner ℂ (A w) (E n) =
      inner ℂ (w + G n) (r n) + inner ℂ (s n) (E n) + inner ℂ (ψ n) (d n) := by
    have hzero : inner ℂ (G n) (c n) = 0 := by
      simpa only [inner_zero_left] using ((hG n).green (hH n)).symm
    have hcurl : inner ℂ (C n) (E n) = inner ℂ (ψ n) (d n) := (hψ n).green (hE n)
    have hsymm : inner ℂ (Aₙ n (w + G n)) (E n) = inner ℂ (w + G n) (Aₙ n (E n)) :=
      (hAₙ n).isSymmetric _ _
    have hadd : inner ℂ (w + G n) (c n) = inner ℂ w (c n) := by
      rw [inner_add_left, hzero, add_zero]
    simp only [r, s, inner_sub_right, inner_sub_left, hsymm, ← hcurl, hadd]
    abel
  simpa only [heq, add_zero] using (h1.add h2).add h3

/-- Bounded curl pairs with small constitutive defects converge weakly to the
constitutive law tested by the correctors. Single Fourier modes separate the
limiting polarizations. -/
theorem constitutive_limit_of_cellCorrectors {a : ℝ} {k : Wave}
    (Aₙ : ℕ → CellL2 →L[ℂ] CellL2) (A : CellL2 →L[ℂ] CellL2)
    (hAₙ : ∀ n, IsSelfAdjoint (Aₙ n)) (hA : IsSelfAdjoint A)
    (H E c d : ℕ → CellL2) (hH : ∀ n, CellCurl a k (H n) (c n))
    (hE : ∀ n, CellCurl a k (E n) (d n))
    {BE BD : ℝ} (hbE : ∀ n, ‖E n‖ ≤ BE) (hbD : ∀ n, ‖d n‖ ≤ BD)
    (hr : Tendsto (fun n => c n - Aₙ n (E n)) atTop (𝓝 0))
    {e f : CellL2}
    (he : ∀ w : CellL2, Tendsto (fun n => inner ℂ w (E n)) atTop (𝓝 (inner ℂ w e)))
    (hf : ∀ w : CellL2, Tendsto (fun n => inner ℂ w (c n)) atTop (𝓝 (inner ℂ w f)))
    (hcorr : HasCellCorrectors a k Aₙ A) : f = A e := by
  apply Subtype.ext
  funext q
  apply ext_inner_left ℂ
  intro v
  let w : CellL2 := lp.single 2 q v
  obtain ⟨G, ψ, C, hG, ⟨BG, hbG⟩, hψ, hsmall, hs⟩ := hcorr q v
  have hlim := corrected_pairing_tendsto Aₙ A hAₙ H E c d hH hE hbE hbD hr w G ψ C
    hG hbG hψ hsmall hs
  have hweak := (hf w).sub (he (A w))
  have heq : inner ℂ w f = inner ℂ (A w) e :=
    sub_eq_zero.mp (tendsto_nhds_unique hweak hlim)
  have hsymmetric : inner ℂ (A w) e = inner ℂ w (A e) := hA.isSymmetric w e
  simpa only [w, lp.inner_single_left] using heq.trans hsymmetric

end Maxwell.Fiber
