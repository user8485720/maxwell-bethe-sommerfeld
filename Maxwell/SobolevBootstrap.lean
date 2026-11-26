import Maxwell.ElectricDerivatives

/-! # Iteration of first-order electric and magnetic regularity -/
noncomputable section
namespace Maxwell.Fiber
open scoped InnerProductSpace

/-- Integral Sobolev regularity on the Fourier cell, including mixed derivatives. -/
def CellSobolev : ℕ → CellL2 → Prop
  | 0, _ => True
  | n+1, u => ∃ h : CellH1 u, ∀ j, CellSobolev n (cellDerivative h j)

theorem CellSobolev.add {n : ℕ} {u v : CellL2} (hu : CellSobolev n u)
    (hv : CellSobolev n v) : CellSobolev n (u+v) := by
  induction n generalizing u v with
  | zero => trivial
  | succ n ih =>
    obtain ⟨h₁,hu⟩ := hu
    obtain ⟨h₂,hv⟩ := hv
    exact ⟨h₁.add h₂,fun j => (cellDerivative_add h₁ h₂ j).symm ▸ ih (hu j) (hv j)⟩

theorem CellSobolev.lower {n : ℕ} {u : CellL2} (hu : CellSobolev (n+1) u) : CellSobolev n u := by
  induction n generalizing u with
  | zero => trivial
  | succ n ih =>
    obtain ⟨h,hd⟩ := hu
    exact ⟨h,fun j => ih (hd j)⟩

theorem cellSobolev_zero (n : ℕ) : CellSobolev n 0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨cellH1_zero,fun j => ?_⟩
    rwa [cellDerivative_zero]

/-- A family of materials is closed under differentiation when the material
derivatives again act as multipliers and satisfy the weak product rule. -/
def CellProductRule (M : Set (CellL2 →L[ℂ] CellL2)) : Prop :=
  ∀ A ∈ M, ∃ B : Axis → CellL2 →L[ℂ] CellL2, (∀ j, B j ∈ M) ∧
    ∀ (u : CellL2) (hu : CellH1 u), ∃ hAu : CellH1 (A u), ∀ j,
      cellDerivative hAu j = A (cellDerivative hu j) + B j u

theorem CellSobolev.map_of_productRule {M : Set (CellL2 →L[ℂ] CellL2)} (hM : CellProductRule M)
    {A : CellL2 →L[ℂ] CellL2} (hA : A ∈ M) {n : ℕ} {u : CellL2}
    (hu : CellSobolev n u) : CellSobolev n (A u) := by
  induction n generalizing A u with
  | zero => trivial
  | succ n ih =>
    obtain ⟨B,hB,hprod⟩ := hM A hA
    have hlow := hu.lower
    obtain ⟨h,hd⟩ := hu
    obtain ⟨hAu,hder⟩ := hprod u h
    refine ⟨hAu, fun j => ?_⟩
    rw [hder]
    exact (ih hA (hd j)).add (ih (hB j) hlow)

/-- A first-order estimate for the longitudinal electric component in the presence
of an H¹ constitutive source. -/
def SourceRegularity (a : ℝ) (k : Wave) (A : CellL2 →L[ℂ] CellL2) : Prop :=
  ∀ {H E F d : CellL2}, CellCurl a k H (A E + F) → CellCurl a k E d → CellH1 F → CellH1 E

/-- Bootstrap two weak curl equations, allowing smooth sources in both equations.
At each step the differentiated material contributes only a lower derivative of the field. -/
theorem cellSobolev_of_curl_system {a : ℝ} {k : Wave} {M : Set (CellL2 →L[ℂ] CellL2)}
    (hM : CellProductRule M) {A B : CellL2 →L[ℂ] CellL2} (hA : A ∈ M) (hB : B ∈ M)
    (regA : SourceRegularity a k A) (regB : SourceRegularity a k B) (n : ℕ)
    {H E F G : CellL2} (hH : CellCurl a k H (A E + F)) (hE : CellCurl a k E (B H + G))
    (hF : CellSobolev n F) (hG : CellSobolev n G) : CellSobolev n H ∧ CellSobolev n E := by
  induction n generalizing H E F G with
  | zero => exact ⟨trivial,trivial⟩
  | succ n ih =>
    obtain ⟨dA,hmA,hrA⟩ := hM A hA
    obtain ⟨dB,hmB,hrB⟩ := hM B hB
    obtain ⟨lowH,lowE⟩ := ih hH hE hF.lower hG.lower
    obtain ⟨f₁,df⟩ := hF
    obtain ⟨g₁,dg⟩ := hG
    have e₁ := regA hH hE f₁
    have h₁ := regB hE hH g₁
    obtain ⟨a₁,da⟩ := hrA E e₁
    obtain ⟨b₁,db⟩ := hrB H h₁
    have hh (j : Axis) : CellSobolev n (cellDerivative h₁ j) ∧ CellSobolev n (cellDerivative e₁ j) := by
      have h₀ := hH.cellDerivative h₁ (a₁.add f₁) j
      have h₀' := hE.cellDerivative e₁ (b₁.add g₁) j
      rw [cellDerivative_add a₁ f₁ j, da j, add_assoc] at h₀
      rw [cellDerivative_add b₁ g₁ j, db j, add_assoc] at h₀'
      exact ih h₀ h₀' ((lowE.map_of_productRule hM (hmA j)).add (df j))
        ((lowH.map_of_productRule hM (hmB j)).add (dg j))
    exact ⟨⟨h₁,fun j => (hh j).1⟩,⟨e₁,fun j => (hh j).2⟩⟩

theorem CellSobolev.coordinate_moment {m : ℕ} {u : CellL2} (hu : CellSobolev m u) (j : Axis) :
    Summable (fun n : Lattice => (n j : ℝ)^(2*m) * ‖u n‖^2) := by
  induction m generalizing u with
  | zero => simpa using (lp.hasSum_norm (p := 2) (by norm_num) u).summable
  | succ m ih =>
    obtain ⟨h,hd⟩ := hu
    have hπ : (2*Real.pi)^2 ≠ 0 := by positivity
    have hsum := (ih (hd j)).mul_left ((2*Real.pi)^2)⁻¹
    apply hsum.congr
    intro n
    rw [cellDerivative_apply, norm_smul, mul_pow ‖cellDerivativeSymbol j n‖ ‖u n‖]
    have hn : ‖cellDerivativeSymbol j n‖^2 = (2*Real.pi)^2 * (n j : ℝ)^2 := by
      simp [cellDerivativeSymbol, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hn, show 2*(m+1) = 2*m+2 by omega, pow_add]
    field_simp

end Maxwell.Fiber
