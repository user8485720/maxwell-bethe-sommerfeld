import Maxwell.BlochAxialSpace
import Maxwell.Bloch
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The real cell Hilbert pairing of smooth Bloch functions -/

noncomputable section
namespace Maxwell.Separation.Smooth

open MeasureTheory Set
open scoped InnerProductSpace

/-- Complex-valued square-integrable functions for the physical volume of the cell.
Its real Hilbert pairing integrates the real part of the complex scalar product. -/
abbrev PhysicalCellL2 (P : ℝ) := Lp ℂ 2 (volume.restrict (Icc (0 : X) (fun _ => P)))

private theorem smooth_memLp (P : ℝ) (f : A) :
    MemLp f.val 2 (volume.restrict (Icc (0 : X) (fun _ => P))) := by
  have hcompact : IsCompact (Icc (0 : X) (fun _ => P)) := isCompact_Icc
  letI : IsFiniteMeasure (volume.restrict (Icc (0 : X) (fun _ => P))) :=
    isFiniteMeasure_restrict.mpr (hcompact.measure_lt_top (μ := volume)).ne
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn (smooth f).continuous.continuousOn
  exact (memLp_const C).mono (smooth f).continuous.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx =>
      (hC x hx).trans (le_abs_self C))

/-- Restrict a smooth function to physical cell volume as an `L²` class. -/
def smoothCellL2 (P : ℝ) : A →ₗ[ℝ] PhysicalCellL2 P where
  toFun f := (smooth_memLp P f).toLp f.val
  map_add' f g := (smooth_memLp P f).toLp_add (smooth_memLp P g)
  map_smul' _ _ := rfl

/-- The real `L²` pairing is the real part of the smooth cell integral. -/
theorem inner_smoothCellL2 (P : ℝ) (f g : A) :
    inner ℝ (smoothCellL2 P f) (smoothCellL2 P g) =
      (cellIntegral P (conjugate f * g)).re := by
  rw [L2.inner_def]
  let S := Icc (0 : X) (fun _ => P)
  have hint : Integrable (conjugate f * g).val (volume.restrict S) :=
    (smooth (conjugate f * g)).continuous.continuousOn.integrableOn_compact isCompact_Icc
  calc
    _ = ∫ x in S, ((conjugate f * g).val x).re := by
      apply integral_congr_ae
      filter_upwards [(smooth_memLp P f).coeFn_toLp, (smooth_memLp P g).coeFn_toLp] with x hf hg
      change inner ℝ ((smooth_memLp P f).toLp f.val x) ((smooth_memLp P g).toLp g.val x) = _
      rw [hf, hg, Complex.inner]
      change (g.val x * star (f.val x)).re = (star (f.val x) * g.val x).re
      rw [mul_comm]
    _ = _ := integral_re hint

private theorem cell_subset_closure_interior {P : ℝ} (hP : 0 < P) :
    Icc (0 : X) (fun _ => P) ⊆ closure (interior (Icc (0 : X) (fun _ => P))) := by
  let U : Set X := univ.pi (fun _ : Axis => Ioo (0 : ℝ) P)
  have hUo : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hUi : U ⊆ Icc (0 : X) (fun _ => P) := by
    intro x hx
    exact ⟨fun i => (mem_pi.mp hx i (mem_univ _)).1.le,
      fun i => (mem_pi.mp hx i (mem_univ _)).2.le⟩
  have hcl : Icc (0 : X) (fun _ => P) ⊆ closure U := by
    change Icc (0 : X) (fun _ => P) ⊆ closure (univ.pi (fun _ : Axis => Ioo (0 : ℝ) P))
    rw [closure_pi_set]
    intro x hx
    apply mem_pi.mpr
    intro i _
    rw [closure_Ioo hP.ne]
    exact ⟨hx.1 i, hx.2 i⟩
  exact hcl.trans (closure_mono (interior_maximal hUi hUo))

private theorem bloch_norm_periodic_lattice {P : ℝ} {ρ : Vector ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) {f : A} (hf : f ∈ blochSpace P ρ)
    (n : Bloch.Lattice) :
    Function.Periodic (fun x => ‖f.val x‖) (Bloch.latticeVector P n) := by
  classical
  have hunit (i : Axis) : ‖ρ i‖ = 1 := by
    have e := congrArg (fun w : ℂ => ‖w‖) (hρ i)
    simp only [norm_mul, norm_star, norm_one] at e
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [pow_two, mul_one] using e)
  have haxis (i : Axis) : Function.Periodic (fun x => ‖f.val x‖) (P • dir i) := by
    intro x
    change ‖f.val (x + P • dir i)‖ = ‖f.val x‖
    rw [hf i x, norm_mul, hunit, one_mul]
  have hfin (s : Finset Axis) :
      Function.Periodic (fun x => ‖f.val x‖) (∑ i ∈ s, n i • (P • dir i)) := by
    induction s using Finset.induction_on with
    | empty => simp [Function.Periodic]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ((haxis i).zsmul (n i)).add_period ih
  have he : Bloch.latticeVector P n = ∑ i : Axis, n i • (P • dir i) := by
    funext j
    simp [Bloch.latticeVector, dir, Finset.sum_apply, Pi.single_apply, zsmul_eq_mul, mul_ite,
      mul_comm]
  rw [he]
  exact hfin Finset.univ

/-- The real-linear cell restriction of smooth functions with prescribed Bloch phases. -/
def blochCellL2 (P : ℝ) (ρ : Vector ℂ) : blochSpace P ρ →ₗ[ℝ] PhysicalCellL2 P :=
  (smoothCellL2 P).comp (blochSpace P ρ).subtype

/-- A smooth Bloch field is determined by its `L²` class on one cell. -/
theorem blochCellL2_injective {P : ℝ} (hP : 0 < P) {ρ : Vector ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) : Function.Injective (blochCellL2 P ρ) := by
  suffices hzero : ∀ f : blochSpace P ρ, blochCellL2 P ρ f = 0 → f = 0 by
    intro f g hfg
    let d : blochSpace P ρ := ⟨f.val - g.val, (blochSpace P ρ).sub_mem f.property g.property⟩
    have hd : blochCellL2 P ρ d = 0 := by
      change smoothCellL2 P (f.val - g.val) = 0
      change smoothCellL2 P f.val = smoothCellL2 P g.val at hfg
      rw [map_sub, hfg, sub_self]
    apply Subtype.ext
    apply Subtype.ext
    funext x
    have e := congrArg (fun u : blochSpace P ρ => u.val.val x) (hzero d hd)
    exact sub_eq_zero.mp (show f.val.val x - g.val.val x = 0 from e)
  intro f hf
  have hAE : (f.val : A).val =ᵐ[volume.restrict (Icc (0 : X) (fun _ => P))] (0 : X → ℂ) := by
    change (smooth_memLp P f.val).toLp f.val.val = 0 at hf
    rw [← (smooth_memLp P (0 : A)).toLp_zero] at hf
    exact (MemLp.toLp_eq_toLp_iff _ _).mp hf
  have hcell := Measure.eqOn_of_ae_eq hAE (smooth f.val).continuous.continuousOn
    continuous_zero.continuousOn (cell_subset_closure_interior hP)
  apply Subtype.ext
  apply Subtype.ext
  funext x
  let n := Bloch.cellIndex P x
  let y := x - Bloch.latticeVector P n
  have hzero : y ∈ Bloch.cellAt P 0 := by
    change Bloch.cellIndex P (x - Bloch.latticeVector P n) = -(0 : Bloch.Lattice)
    rw [Bloch.cellIndex_sub hP.ne']
    simp [n]
  have hy := (Bloch.mem_cell_zero_iff hP y).mp hzero
  have hfy : f.val.val y = 0 := hcell ⟨fun i => (hy i).1, fun i => (hy i).2.le⟩
  have hper := bloch_norm_periodic_lattice hρ f.property n y
  change ‖f.val.val (y + Bloch.latticeVector P n)‖ = ‖f.val.val y‖ at hper
  have hxy : y + Bloch.latticeVector P n = x := sub_add_cancel _ _
  rw [hxy, hfy, norm_zero] at hper
  exact norm_eq_zero.mp hper

/-- Restrict any smooth subspace contained in the prescribed Bloch space to cell volume. -/
def subspaceCellL2 {P : ℝ} {ρ : Vector ℂ} {U : Submodule ℝ A}
    (hU : U ≤ blochSpace P ρ) : U →ₗ[ℝ] PhysicalCellL2 P :=
  (blochCellL2 P ρ).comp (Submodule.inclusion hU)

theorem subspaceCellL2_injective {P : ℝ} (hP : 0 < P) {ρ : Vector ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) {U : Submodule ℝ A} (hU : U ≤ blochSpace P ρ) :
    Function.Injective (subspaceCellL2 hU) := by
  intro f g h
  exact Subtype.ext (congrArg (fun a : blochSpace P ρ => a.val) (blochCellL2_injective hP hρ h))

theorem inner_subspaceCellL2 {P : ℝ} {ρ : Vector ℂ} {U : Submodule ℝ A}
    (hU : U ≤ blochSpace P ρ) (f g : U) :
    inner ℝ (subspaceCellL2 hU f) (subspaceCellL2 hU g) =
      (cellIntegral P (conjugate f.val * g.val)).re :=
  inner_smoothCellL2 P f.val g.val

end Maxwell.Separation.Smooth
