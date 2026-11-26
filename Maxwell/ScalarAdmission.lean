import Maxwell.AxialRealization
import Maxwell.AxialDimension
import Maxwell.BlochInner

/-! # Exact Hill admission for smooth separated Maxwell fields -/
noncomputable section
namespace Maxwell.Separation.Smooth
open scoped ContDiff

/-- The three scalar levels belong to the Hill fibers with the original physical phases. -/
def HillLevels {P : ℝ} (hP : 0 < P) (k l : X) (t : ℝ) (v : Axis → ℝ → ℝ)
    (hv : ∀ i, Continuous (v i)) (hp : ∀ i, Function.Periodic (v i) P) (μ : X) : Prop :=
  ∀ i, Hill.discriminant (q := fun s => -(t-l i) * v i s - μ i)
    (by fun_prop (disch := exact hv _)) hP (fun s => by simp only [hp i s]) = 2 * Real.cos (P * k i)

/-- A nonzero scalar Bloch solution supplies a joint Hill tuple satisfying every
linear relation of its three axial Schrödinger operators. -/
theorem hill_levels_of_scalar_bloch {P t b : ℝ} (hP : 0 < P) (k l : X) (V : Vector A)
    (ha : Axial calculus V) (v : Axis → ℝ → ℝ) (hv : ∀ i, Continuous (v i))
    (hp : ∀ i, Function.Periodic (v i) P) (hV : ∀ i x, (V i).val x = (v i (x i) : ℂ))
    (B : Axis → ℝ) (hB : ∀ i x, ‖(V i).val x‖ ≤ B i)
    (f : A) (hf : f ≠ 0) (hphase : f ∈ blochSpace P (coordinateCharacter P k))
    (hE : (∑ i, axialOperator calculus V l t i f) = c b * f) :
    ∃ μ : X, HillLevels hP k l t v hv hp μ ∧ ∀ (w : Axis → ℝ) (a : ℝ),
      (∑ i, w i • axialOperator calculus V l t i f) = a • f → (∑ i, w i * μ i) = a := by
  letI := finiteDimensional_axialEnergySpace hP k V l t b B hB
  have incl : blochEnergySpace P k V l t b ≤ blochSpace P (coordinateCharacter P k) := inf_le_left
  have hmem : f ∈ blochEnergySpace P k V l t b :=
    mem_axialEnergySpace.mpr ⟨hphase, hE⟩
  exact hill_levels_of_cell_inner hP k l V ha v hv hp hV (subspaceCellL2 incl)
    (subspaceCellL2_injective hP (coordinateCharacter_unit P k) incl)
    (inner_subspaceCellL2 incl) ⟨f, hmem⟩ hf

/-- Necessary conditions on the Hill levels for both regular chambers and each pole. -/
def SeparatedHillAdmission {P : ℝ} (hP : 0 < P) (k l : X) (t E : ℝ) (v : Axis → ℝ → ℝ)
    (hv : ∀ i, Continuous (v i)) (hp : ∀ i, Function.Periodic (v i) P) : Prop :=
  ∃ μ : X, HillLevels hP k l t v hv hp μ ∧ (∑ i, μ i) = E ∧
    (((∀ i, t ≠ l i) ∧ (∑ i, μ i / (t-l i)) = 0) ∨
      ∃ m : Axis, t = l m ∧ μ m = 0 ∧ (∑ i ∈ Finset.univ.erase m, μ i) = E)

/-- A smooth hidden-symmetry eigenfield at any parameter produces the true one-dimensional
Hill levels. This includes the pole case in which its scalar divergence potential vanishes. -/
theorem admission_of_smooth_eigencomponents {P E t : ℝ} (hP : 0 < P) (k l : X)
    (hl : Function.Injective l) (V : Vector A) (ha : Axial calculus V)
    (v : Axis → ℝ → ℝ) (hv : ∀ i, Continuous (v i)) (hp : ∀ i, Function.Periodic (v i) P)
    (hV : ∀ i x, (V i).val x = (v i (x i) : ℂ)) (B : Axis → ℝ)
    (hB : ∀ i x, ‖(V i).val x‖ ≤ B i)
    {F : Vector A} {f : A} (hF : F ≠ 0) (hFphase : ∀ i, F i ∈ blochSpace P (coordinateCharacter P k))
    (hfphase : f ∈ blochSpace P (coordinateCharacter P k))
    (hMax : curlCurl calculus F = mulD (base E l V) (potentialSum V) l F)
    (heig : EigenComponents calculus l t F f) (hd : div calculus F = -(potentialSum V * f))
    (hdL : div calculus (diag l F) = base E l V * f) :
    SeparatedHillAdmission hP k l t E v hv hp := by
  classical
  by_cases hreg : ∀ i, t ≠ l i
  · obtain ⟨hf,h₁,h₂⟩ := regular_scalar_equations calculus hreg hF heig hd hdL
    obtain ⟨μ,hμ,hw⟩ := hill_levels_of_scalar_bloch hP k l V ha v hv hp hV B hB f hf hfphase h₁
    refine ⟨μ,hμ,?_,Or.inl ⟨hreg, ?_⟩⟩
    · simpa only [one_mul] using hw (fun _ => 1) E (by simpa only [Algebra.smul_def, map_one, one_mul] using h₁)
    · simpa only [div_eq_inv_mul] using hw (fun i => (t-l i)⁻¹) 0
        (by simpa only [Algebra.smul_def, map_zero, zero_mul] using h₂)
  · push_neg at hreg
    obtain ⟨m,rfl⟩ := hreg
    obtain ⟨g,hgsrc,hg,hdm,h₁⟩ := pole_scalar_equation_with_witness calculus m hl hF hMax heig hd hdL
    have hpg : g ∈ blochSpace P (coordinateCharacter P k) :=
      hgsrc.elim (fun h => h ▸ hfphase) (fun h => h ▸ hFphase m)
    have hzero : axialOperator calculus V l (l m) m g = 0 := by simp [axialOperator, hdm]
    have hsum := Finset.sum_erase_add (s := Finset.univ) (fun i => axialOperator calculus V l (l m) i g)
      (Finset.mem_univ m)
    simp only [hzero, add_zero, h₁] at hsum
    obtain ⟨μ,hμ,hw⟩ := hill_levels_of_scalar_bloch hP k l V ha v hv hp hV B hB g hg hpg hsum.symm
    have htot : (∑ i, μ i) = E := by
      simpa only [one_mul] using hw (fun _ => 1) E (by simpa only [Algebra.smul_def, map_one, one_mul] using hsum.symm)
    have hzer : μ m = 0 := by
      simpa using hw (fun i => if m = i then 1 else 0) 0 (by simp [ite_smul, hzero])
    refine ⟨μ,hμ,htot,Or.inr ⟨m,rfl,hzer,?_⟩⟩
    simpa only [hzer, add_zero, htot] using Finset.sum_erase_add (s := Finset.univ) μ (Finset.mem_univ m)

end Maxwell.Separation.Smooth
