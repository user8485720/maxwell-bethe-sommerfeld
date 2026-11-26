import Maxwell.AxialSlice
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-! # Joint axial levels in a finite-dimensional space of smooth Bloch functions -/

noncomputable section
namespace Maxwell.Separation
open scoped Function InnerProductSpace

/-- A joint eigenvector can be chosen so that its tuple satisfies every scalar linear
relation obeyed by the axial operators on the given vector. -/
theorem joint_levels_of_relations {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (T : Axis → H →ₗ[ℝ] H) (hs : ∀ i, (T i).IsSymmetric)
    (hc : Pairwise (Commute on T)) {f : H} (hf : f ≠ 0) :
    ∃ (μ : Axis → ℝ) (g : H), g ≠ 0 ∧ (∀ i, T i g = μ i • g) ∧
      ∀ (w : Axis → ℝ) (b : ℝ), (∑ i, w i • T i f) = b • f → (∑ i, w i * μ i) = b := by
  classical
  let S (μ : Axis → ℝ) : Submodule ℝ H := ⨅ i, Module.End.eigenspace (T i) (μ i)
  have htop : (⨆ μ, S μ) = ⊤ := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hs hc
  obtain ⟨μ,g,hg,hgf⟩ : ∃ μ, ∃ g ∈ S μ, inner ℝ g f ≠ 0 := by
    by_contra! hall
    have hor : f ∈ ⨅ μ, (S μ)ᗮ := (Submodule.mem_iInf _).mpr fun μ => ((S μ).mem_orthogonal _).mpr (hall μ)
    rw [Submodule.iInf_orthogonal, htop, Submodule.top_orthogonal_eq_bot] at hor
    exact hf hor
  have he (i : Axis) : T i g = μ i • g := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hg i)
  refine ⟨μ,g,fun h => hgf (by rw [h, inner_zero_left]),he,?_⟩
  intro w b h
  have h' := congrArg (inner ℝ g) h
  have hi (i : Axis) : inner ℝ g (w i • T i f) = (w i * μ i) * inner ℝ g f := by
    rw [real_inner_smul_right, ← hs i, he, real_inner_smul_left, mul_assoc]
  rw [inner_sum, real_inner_smul_right] at h'
  simp only [hi, ← Finset.sum_mul] at h'
  exact mul_right_cancel₀ hgf h'

namespace Smooth

/-- Common eigenlevels of the smooth axial operators satisfy the actual Hill phase equations
and all linear energy constraints of the original scalar field. The finite-dimensional
invariant realization and its symmetry are the remaining analytic inputs. -/
theorem exists_hill_levels_of_realization {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (T : Axis → H →ₗ[ℝ] H) (hs : ∀ i, (T i).IsSymmetric)
    (hc : Pairwise (Commute on T)) (J : H →ₗ[ℝ] A) (hJ : Function.Injective J)
    {P t : ℝ} (hP : 0 < P) (θ l : Vector ℝ) (V : Vector A) (v : Axis → ℝ → ℝ)
    (hv : ∀ i, Continuous (v i)) (hp : ∀ i, Function.Periodic (v i) P)
    (hV : ∀ i x, (V i).val x = (v i (x i) : ℂ))
    (hphase : ∀ g i x, (J g).val (x + P • dir i) =
      Complex.exp ((θ i : ℂ) * Complex.I) * (J g).val x)
    (hax : ∀ g i, J (T i g) = axialOperator calculus V l t i (J g)) {f : H} (hf : f ≠ 0) :
    ∃ μ : Axis → ℝ,
      (∀ i, Hill.discriminant (q := fun s => -(t-l i) * v i s - μ i)
        (by fun_prop (disch := exact hv _)) hP (fun s => by simp only [hp i s]) =
        2 * Real.cos (θ i)) ∧
      ∀ (w : Axis → ℝ) (b : ℝ),
        (∑ i, w i • axialOperator calculus V l t i (J f)) = b • J f → (∑ i, w i * μ i) = b := by
  obtain ⟨μ,g,hg,he,hr⟩ := joint_levels_of_relations T hs hc hf
  refine ⟨μ, ?_, ?_⟩
  · intro i
    apply discriminant_of_axial_eigenfunction hP i l V (v i) (hv i) (hp i) (hV i) (J g)
      (fun h => hg (hJ (h.trans J.map_zero.symm))) (hphase g i)
    rw [← hax, he, map_smul, Algebra.smul_def]
  · intro w b h
    apply hr w b
    apply hJ
    simpa only [map_sum, map_smul, hax] using h

end Smooth
end Maxwell.Separation
