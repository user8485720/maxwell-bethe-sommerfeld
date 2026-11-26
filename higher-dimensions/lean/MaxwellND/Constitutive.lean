import MaxwellND.Cell

/-! # Weak constitutive limits from cell correctors -/

noncomputable section
namespace MaxwellND.Cell
variable {dimen : ℕ}

open Filter
open scoped Topology InnerProductSpace

/-- For each single Fourier mode, an electric correction has vanishing exterior derivative.
The flux correction is the codifferential of an alternating two-form tending to zero. -/
def HasMovingCellCorrectors (k : ℕ → Symbol.Wavevector dimen) (Aₙ : ℕ → (Electric dimen) →L[ℂ] (Electric dimen))
    (A : (Electric dimen) →L[ℂ] (Electric dimen)) : Prop :=
  ∀ q : Lattice dimen, ∀ v : ElectricMode dimen,
    let w : (Electric dimen) := lp.single 2 q v
    ∃ (G : ℕ → Electric dimen) (ψ : ℕ → Magnetic dimen) (C : ℕ → Electric dimen),
      (∀ n, Exterior (k n) (G n) 0) ∧ (∃ B : ℝ, ∀ n, ‖G n‖ ≤ B) ∧
      (∀ n, (∀ m, Alternating (ψ n m)) ∧ Codifferential (k n) (ψ n) (C n)) ∧ Tendsto ψ atTop (𝓝 0) ∧
      Tendsto (fun n => Aₙ n (w + G n) - A w - C n) atTop (𝓝 0)

/-- Correctors restrict to every sequence of material indices tending to infinity. -/
theorem HasMovingCellCorrectors.comp {k : ℕ → Symbol.Wavevector dimen}
    {Aₙ : ℕ → (Electric dimen) →L[ℂ] (Electric dimen)} {A : (Electric dimen) →L[ℂ] (Electric dimen)}
    (h : HasMovingCellCorrectors k Aₙ A) {ι : ℕ → ℕ} (hι : Tendsto ι atTop atTop) :
    HasMovingCellCorrectors (k ∘ ι) (Aₙ ∘ ι) A := by
  intro q v
  obtain ⟨G, ψ, C, hG, ⟨B, hB⟩, hψ, hsmall, hs⟩ := h q v
  exact ⟨G ∘ ι, ψ ∘ ι, C ∘ ι, fun n => hG (ι n), ⟨B, fun n => hB (ι n)⟩,
    fun n => hψ (ι n), hsmall.comp hι, hs.comp hι⟩

/-- The fixed-wavevector form of the same corrector condition. -/
abbrev HasCellCorrectors (k : Symbol.Wavevector dimen) (Aₙ : ℕ → Electric dimen →L[ℂ] Electric dimen)
    (A : Electric dimen →L[ℂ] Electric dimen) : Prop := HasMovingCellCorrectors (fun _ => k) Aₙ A

/-- Correctors restrict to every sequence of material indices tending to infinity. -/
theorem HasCellCorrectors.comp {k : Symbol.Wavevector dimen}
    {Aₙ : ℕ → (Electric dimen) →L[ℂ] (Electric dimen)} {A : (Electric dimen) →L[ℂ] (Electric dimen)}
    (h : HasCellCorrectors k Aₙ A) {ι : ℕ → ℕ} (hι : Tendsto ι atTop atTop) :
    HasCellCorrectors k (Aₙ ∘ ι) A :=
  HasMovingCellCorrectors.comp h hι

private theorem inner_tendsto_zero_of_bounded_left {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (u v : ℕ → X) {B : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ B) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n => inner ℂ (u n) (v n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  have hsmall : Tendsto (fun n => B * ‖v n‖) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using hv.norm.const_mul B
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hu n) (norm_nonneg _))) hsmall

private theorem inner_tendsto_zero_of_bounded_right {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (u v : ℕ → X) {B : ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hv : ∀ n, ‖v n‖ ≤ B) :
    Tendsto (fun n => inner ℂ (u n) (v n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  have hsmall : Tendsto (fun n => ‖u n‖ * B) atTop (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using hu.norm.mul_const B
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hv n) (norm_nonneg _))) hsmall

/-- Test the constitutive defect against a corrected electric field. Green's
identity removes the closed electric correction and transfers the flux derivative onto the
actual electric field. -/
private theorem corrected_pairing_tendsto {k : ℕ → Symbol.Wavevector dimen}
    (Aₙ : ℕ → (Electric dimen) →L[ℂ] (Electric dimen)) (A : (Electric dimen) →L[ℂ] (Electric dimen))
    (hAₙ : ∀ n, IsSelfAdjoint (Aₙ n))
    (H : ℕ → Magnetic dimen) (E c : ℕ → Electric dimen) (d : ℕ → Magnetic dimen)
    (hH : ∀ n, (∀ m, Alternating (H n m)) ∧ Codifferential (k n) (H n) (c n))
    (hE : ∀ n, Exterior (k n) (E n) (d n))
    {BE BD : ℝ} (hbE : ∀ n, ‖E n‖ ≤ BE) (hbD : ∀ n, ‖d n‖ ≤ BD)
    (hr : Tendsto (fun n => c n - Aₙ n (E n)) atTop (𝓝 0))
    (w : (Electric dimen)) (G : ℕ → Electric dimen) (ψ : ℕ → Magnetic dimen) (C : ℕ → Electric dimen)
    (hG : ∀ n, Exterior (k n) (G n) 0) {BG : ℝ} (hbG : ∀ n, ‖G n‖ ≤ BG)
    (hψ : ∀ n, (∀ m, Alternating (ψ n m)) ∧ Codifferential (k n) (ψ n) (C n)) (hsmall : Tendsto ψ atTop (𝓝 0))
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
      inner ℂ (w + G n) (r n) + inner ℂ (s n) (E n) + (2 : ℂ)⁻¹ * inner ℂ (ψ n) (d n) := by
    have hzero : inner ℂ (G n) (c n) = 0 := by
      have h := green (hH n).1 (hG n) (hH n).2
      rw [inner_zero_right] at h
      have hcg : inner ℂ (c n) (G n) = 0 := (mul_eq_zero.mp h.symm).resolve_left (by norm_num)
      rw [← inner_conj_symm, hcg, map_zero]
    have hcurl : (2 : ℂ)⁻¹ * inner ℂ (ψ n) (d n) = inner ℂ (C n) (E n) := by
      rw [green (hψ n).1 (hE n) (hψ n).2]
      ring
    have hsymm : inner ℂ (Aₙ n (w + G n)) (E n) = inner ℂ (w + G n) (Aₙ n (E n)) :=
      (hAₙ n).isSymmetric _ _
    have hadd : inner ℂ (w + G n) (c n) = inner ℂ w (c n) := by
      rw [inner_add_left, hzero, add_zero]
    simp only [r, s, inner_sub_right, inner_sub_left, hsymm, hcurl, hadd]
    abel
  simpa only [heq, mul_zero, add_zero] using (h1.add h2).add (h3.const_mul (2 : ℂ)⁻¹)

/-- Bounded electric and magnetic graph pairs with small constitutive defects converge weakly to the
constitutive law tested by the correctors. Single Fourier modes separate the
limiting polarizations. -/
theorem constitutive_limit_of_moving_cellCorrectors {k : ℕ → Symbol.Wavevector dimen}
    (Aₙ : ℕ → (Electric dimen) →L[ℂ] (Electric dimen)) (A : (Electric dimen) →L[ℂ] (Electric dimen))
    (hAₙ : ∀ n, IsSelfAdjoint (Aₙ n)) (hA : IsSelfAdjoint A)
    (H : ℕ → Magnetic dimen) (E c : ℕ → Electric dimen) (d : ℕ → Magnetic dimen)
    (hH : ∀ n, (∀ m, Alternating (H n m)) ∧ Codifferential (k n) (H n) (c n))
    (hE : ∀ n, Exterior (k n) (E n) (d n))
    {BE BD : ℝ} (hbE : ∀ n, ‖E n‖ ≤ BE) (hbD : ∀ n, ‖d n‖ ≤ BD)
    (hr : Tendsto (fun n => c n - Aₙ n (E n)) atTop (𝓝 0))
    {e f : (Electric dimen)}
    (he : ∀ w : (Electric dimen), Tendsto (fun n => inner ℂ w (E n)) atTop (𝓝 (inner ℂ w e)))
    (hf : ∀ w : (Electric dimen), Tendsto (fun n => inner ℂ w (c n)) atTop (𝓝 (inner ℂ w f)))
    (hcorr : HasMovingCellCorrectors k Aₙ A) : f = A e := by
  apply Subtype.ext
  funext q
  apply ext_inner_left ℂ
  intro v
  let w : (Electric dimen) := lp.single 2 q v
  obtain ⟨G, ψ, C, hG, ⟨BG, hbG⟩, hψ, hsmall, hs⟩ := hcorr q v
  have hlim := corrected_pairing_tendsto Aₙ A hAₙ H E c d hH hE hbE hbD hr w G ψ C
    hG hbG hψ hsmall hs
  have hweak := (hf w).sub (he (A w))
  have heq : inner ℂ w f = inner ℂ (A w) e :=
    sub_eq_zero.mp (tendsto_nhds_unique hweak hlim)
  have hsymmetric : inner ℂ (A w) e = inner ℂ w (A e) := hA.isSymmetric w e
  simpa only [w, lp.inner_single_left] using heq.trans hsymmetric

/-- Identification of the limiting dielectric at a fixed Bloch wavevector. -/
theorem constitutive_limit_of_cellCorrectors {k : Symbol.Wavevector dimen}
    (Aₙ : ℕ → (Electric dimen) →L[ℂ] (Electric dimen)) (A : (Electric dimen) →L[ℂ] (Electric dimen))
    (hAₙ : ∀ n, IsSelfAdjoint (Aₙ n)) (hA : IsSelfAdjoint A)
    (H : ℕ → Magnetic dimen) (E c : ℕ → Electric dimen) (d : ℕ → Magnetic dimen)
    (hH : ∀ n, (∀ m, Alternating (H n m)) ∧ Codifferential k (H n) (c n))
    (hE : ∀ n, Exterior k (E n) (d n))
    {BE BD : ℝ} (hbE : ∀ n, ‖E n‖ ≤ BE) (hbD : ∀ n, ‖d n‖ ≤ BD)
    (hr : Tendsto (fun n => c n - Aₙ n (E n)) atTop (𝓝 0))
    {e f : (Electric dimen)}
    (he : ∀ w : (Electric dimen), Tendsto (fun n => inner ℂ w (E n)) atTop (𝓝 (inner ℂ w e)))
    (hf : ∀ w : (Electric dimen), Tendsto (fun n => inner ℂ w (c n)) atTop (𝓝 (inner ℂ w f)))
    (hcorr : HasCellCorrectors k Aₙ A) : f = A e :=
  constitutive_limit_of_moving_cellCorrectors (k := fun _ => k) Aₙ A hAₙ hA H E c d hH hE
    hbE hbD hr he hf hcorr

end MaxwellND.Cell
