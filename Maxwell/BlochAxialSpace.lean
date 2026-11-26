import Maxwell.AxialOperators
import Maxwell.AxialGreen

/-! # Smooth Bloch functions and the invariant separated energy space -/

noncomputable section
namespace Maxwell.Separation.Smooth

/-- Smooth fields with prescribed global Floquet multipliers. -/
def blochSpace (T : ℝ) (ρ : Vector ℂ) : Submodule ℝ A where
  carrier := {g | ∀ i x, g.val (x + T • dir i) = ρ i * g.val x}
  zero_mem' := fun i x => (mul_zero _).symm
  add_mem' := by
    intro f g hf hg i x
    change f.val _ + g.val _ = ρ i * (f.val x + g.val x)
    rw [hf i x, hg i x, mul_add]
  smul_mem' := by
    intro r f hf i x
    change (r : ℂ) * f.val _ = ρ i * ((r : ℂ) * f.val x)
    rw [hf i x]
    ring

theorem faceMultiplier_of_mem_blochSpace {T : ℝ} {ρ : Vector ℂ} {g : A}
    (hg : g ∈ blochSpace T ρ) : FaceMultiplier T ρ g := by
  intro i y
  have he : i.insertNth 0 y + T • dir i = i.insertNth T y := by
    funext j
    induction j using i.succAboveCases with
    | x => simp [dir]
    | p j => simp [dir]
  exact he ▸ hg i (i.insertNth 0 y)

/-- All first derivatives inherit the global Bloch multipliers. -/
theorem partialDer_mem_blochSpace {T : ℝ} {ρ : Vector ℂ} {g : A}
    (hg : g ∈ blochSpace T ρ) (i : Axis) : partialDer i g ∈ blochSpace T ρ := by
  intro j x
  have hfun : (fun y : X => g.val (y + T • dir j)) = (fun y => ρ j * g.val y) :=
    funext (hg j)
  change (fderiv ℝ g.val (x + T • dir j)) (dir i) = ρ j * (fderiv ℝ g.val x) (dir i)
  simp only [← fderiv_comp_add_right (T • dir j), hfun, fderiv_const_mul (differentiable g x),
    ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- A one-coordinate periodic potential preserves every Bloch boundary condition. -/
theorem axialMap_mem_blochSpace {P : ℝ} {ρ : Vector ℂ} (V : Vector A) (l : Vector ℝ) (t : ℝ)
    (v : Axis → ℝ → ℂ) (hp : ∀ i, Function.Periodic (v i) P)
    (hV : ∀ i x, (V i).val x = v i (x i))
    {g : A} (hg : g ∈ blochSpace P ρ) (i : Axis) :
    axialMap calculus V l t i g ∈ blochSpace P ρ := by
  intro j x
  have he := partialDer_mem_blochSpace (partialDer_mem_blochSpace hg i) i
  have hpot : (V i).val (x + P • dir j) = (V i).val x := by
    rw [hV, hV]
    by_cases e : i = j
    · subst j
      simpa [dir] using hp i (x i)
    · simp [dir, Ne.symm e]
  change -((partialDer i (partialDer i g)).val _) - ((t-l i : ℝ) : ℂ) *
      (V i).val _ * g.val _ = ρ j * (-((partialDer i (partialDer i g)).val x) -
      ((t-l i : ℝ) : ℂ) * (V i).val x * g.val x)
  rw [he j x, hpot, hg j x]
  ring

/-- The axial Green identity on the actual global Bloch subspace; the derivative
boundary conditions follow from the multipliers of the two functions. -/
theorem axialMap_symmetric_on_blochSpace {P : ℝ} (hP : 0 ≤ P) {ρ : Vector ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) (V : Vector A) (l : Vector ℝ) (t : ℝ) (i : Axis)
    (hV : ∀ x, star ((V i).val x) = (V i).val x) {f g : A}
    (hf : f ∈ blochSpace P ρ) (hg : g ∈ blochSpace P ρ) :
    cellIntegral P (conjugate (axialMap calculus V l t i f) * g) =
      cellIntegral P (conjugate f * axialMap calculus V l t i g) :=
  axialOperator_cellIntegral_symmetric hP hρ V l t i f g hV
    (faceMultiplier_of_mem_blochSpace hf) (faceMultiplier_of_mem_blochSpace hg)
    (faceMultiplier_of_mem_blochSpace (partialDer_mem_blochSpace hf i))
    (faceMultiplier_of_mem_blochSpace (partialDer_mem_blochSpace hg i))

end Maxwell.Separation.Smooth
