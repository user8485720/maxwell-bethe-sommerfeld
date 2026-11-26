import Maxwell.Separation

/-! # Commuting axial Schrödinger operators and their invariant energy space -/

noncomputable section
namespace Maxwell.Separation

open scoped Function
variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The one-coordinate Schrödinger operator as a real linear map on smooth functions. -/
def axialMap (P : PartialDerivatives A) (V : Vector A) (l : Vector ℝ) (t : ℝ) (i : Axis) :
    A →ₗ[ℝ] A where
  toFun := axialOperator P V l t i
  map_add' f g := by simp only [axialOperator, map_add]; ring
  map_smul' r f := by
    simp only [axialOperator, Derivation.map_smul, RingHom.id_apply]
    simp only [Algebra.smul_def]
    ring

/-- Axial potentials make the three Schrödinger operators commute on the full
smooth domain, including the singular values of the hidden-symmetry parameter. -/
theorem axialMap_commute (P : PartialDerivatives A) (V : Vector A) (hV : Axial P V)
    (l : Vector ℝ) (t : ℝ) (i j : Axis) : Commute (axialMap P V l t i) (axialMap P V l t j) := by
  by_cases eq : i = j
  · rw [eq]
  apply LinearMap.ext
  intro f
  change axialOperator P V l t i (axialOperator P V l t j f) =
      axialOperator P V l t j (axialOperator P V l t i f)
  have hd (i j : Axis) (h : i ≠ j) : P.partialD i (c (t-l j) * V j) = 0 := by
    simp only [Derivation.leibniz, Derivation.map_algebraMap, hV i j h, smul_eq_mul, mul_zero, add_zero]
  have hp (i j : Axis) (h : i ≠ j) (g : A) :
      P.partialD i (c (t-l j) * V j * g) = c (t-l j) * V j * P.partialD i g := by
    rw [Derivation.leibniz, hd i j h, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  simp only [axialOperator, map_sub (P.partialD i), map_sub (P.partialD j),
    map_neg (P.partialD i), map_neg (P.partialD j), hp i j eq, hp j i (Ne.symm eq), P.commute i j]
  ring

/-- Solutions of the scalar total-energy equation inside a Bloch function space. -/
def axialEnergySpace (P : PartialDerivatives A) (V : Vector A) (l : Vector ℝ) (t b : ℝ)
    (U : Submodule ℝ A) : Submodule ℝ A :=
  U ⊓ Module.End.eigenspace (∑ i, axialMap P V l t i) b

theorem mem_axialEnergySpace {P : PartialDerivatives A} {V : Vector A} {l : Vector ℝ}
    {t b : ℝ} {U : Submodule ℝ A} {f : A} : f ∈ axialEnergySpace P V l t b U ↔
      f ∈ U ∧ (∑ i, axialOperator P V l t i f) = b • f := by
  change (f ∈ U ∧ f ∈ Module.End.eigenspace (∑ i, axialMap P V l t i) b) ↔ _
  rw [Module.End.mem_eigenspace_iff, LinearMap.sum_apply]
  rfl

/-- Each axial operator preserves the total-energy eigenspace whenever it preserves
the Bloch condition. -/
theorem axialMap_mem_energySpace (P : PartialDerivatives A) (V : Vector A) (hV : Axial P V)
    (l : Vector ℝ) (t b : ℝ) (U : Submodule ℝ A) (hU : ∀ i, ∀ f ∈ U, axialMap P V l t i f ∈ U)
    {f : A} (hf : f ∈ axialEnergySpace P V l t b U) (i : Axis) :
    axialMap P V l t i f ∈ axialEnergySpace P V l t b U := by
  have h := (mem_axialEnergySpace.mp hf).2
  refine mem_axialEnergySpace.mpr ⟨hU i f hf.1, ?_⟩
  change (∑ j, axialMap P V l t j (axialMap P V l t i f)) = _
  have he (j : Axis) : axialMap P V l t j (axialMap P V l t i f) =
      axialMap P V l t i (axialMap P V l t j f) :=
    DFunLike.congr_fun (axialMap_commute P V hV l t j i).eq f
  simp only [he, ← map_sum]
  change axialMap P V l t i (∑ j, axialOperator P V l t j f) = _
  rw [h, map_smul]

end Maxwell.Separation
