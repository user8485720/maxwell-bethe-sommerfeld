import Maxwell.FiberModes
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Weak compactness of bounded sequences in the cell Fourier space -/

noncomputable section
namespace Maxwell.Fiber

open Filter Set Topology TopologicalSpace
open scoped InnerProductSpace

/-- Finite sums of single-mode fields with coefficients in a fixed countable
dense subset of the polarization space are dense in the cell Fourier space. -/
theorem cellL2_separableSpace : SeparableSpace CellL2 := by
  classical
  let d (x : Σ s : Finset Lattice, s → ℕ) : CellL2 :=
    ∑ i : x.1, lp.single (E := fun _ : Lattice => Polarization) 2 i.val (denseSeq Polarization (x.2 i))
  apply SeparableSpace.of_denseRange d
  intro u
  apply isClosed_closure.mem_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) u)
  refine Eventually.of_forall fun s => ?_
  let F (v : s → Polarization) : CellL2 :=
    ∑ i : s, lp.single (E := fun _ : Lattice => Polarization) 2 i.val (v i)
  let D : (s → ℕ) → (s → Polarization) := fun x i => denseSeq Polarization (x i)
  have hD : DenseRange D := DenseRange.piMap (fun _ => denseRange_denseSeq Polarization)
  have hF : Continuous F := continuous_finset_sum _ fun i _ =>
    (lp.singleContinuousLinearMap ℂ (fun _ : Lattice => Polarization) 2 i.val).continuous.comp
      (continuous_apply i)
  have himage : F '' range D ⊆ range d := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨⟨s, x⟩, rfl⟩
  have hmem : F (fun i => u i.val) ∈ closure (range d) :=
    closure_mono himage (image_closure_subset_closure_image hF
      (mem_image_of_mem F (hD fun i => u i.val)))
  have he : F (fun i => u i.val) = ∑ i ∈ s, lp.single (E := fun _ : Lattice => Polarization) 2 i (u i) := by
    change (∑ i : s, lp.single (E := fun _ : Lattice => Polarization) 2 i.val (u i.val)) = _
    rw [← Finset.attach_eq_univ]
    exact Finset.sum_attach s (fun i => lp.single (E := fun _ : Lattice => Polarization) 2 i (u i))
  exact he ▸ hmem

/-- Bounded sequences have a subsequence converging against every cell Fourier
test field, by sequential Banach–Alaoglu and the Hilbert-space Riesz map. -/
theorem exists_weak_subsequence_cellL2 (u : ℕ → CellL2) (B : ℝ)
    (h : ∀ n, ‖u n‖ ≤ B) :
    ∃ (v : CellL2) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ w : CellL2, Tendsto (fun n => inner ℂ w (u (φ n))) atTop (𝓝 (inner ℂ w v)) := by
  letI := cellL2_separableSpace
  let f (n : ℕ) : WeakDual ℂ CellL2 := StrongDual.toWeakDual (InnerProductSpace.toDual ℂ CellL2 (u n))
  have hf (n : ℕ) : f n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ CellL2) B := by
    change WeakDual.toStrongDual (f n) ∈ Metric.closedBall _ _
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖InnerProductSpace.toDual ℂ CellL2 (u n)‖ ≤ B
    simpa only [LinearIsometryEquiv.norm_map] using h n
  obtain ⟨g, _, φ, hφ, hg⟩ :=
    (WeakDual.isSeqCompact_closedBall ℂ CellL2 0 B) hf
  let v := (InnerProductSpace.toDual ℂ CellL2).symm (WeakDual.toStrongDual g)
  refine ⟨v, φ, hφ, fun w => ?_⟩
  have hg' := (WeakDual.eval_continuous (𝕜 := ℂ) w).continuousAt.tendsto.comp hg
  change Tendsto (fun n => inner ℂ (u (φ n)) w) atTop (𝓝 (WeakDual.toStrongDual g w)) at hg'
  rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (E := CellL2)] at hg'
  change Tendsto (fun n => inner ℂ (u (φ n)) w) atTop (𝓝 (inner ℂ v w)) at hg'
  simpa only [← starRingEnd_apply, inner_conj_symm] using hg'.star

/-- Testing against all inner products is equivalent to testing against all
bounded scalar-valued complex-linear maps. -/
theorem tendsto_cellFunctional_of_weak {u : ℕ → CellL2} {v : CellL2}
    (h : ∀ w : CellL2, Tendsto (fun n => inner ℂ w (u n)) atTop (𝓝 (inner ℂ w v)))
    (L : CellL2 →L[ℂ] ℂ) : Tendsto (fun n => L (u n)) atTop (𝓝 (L v)) := by
  simpa only [InnerProductSpace.toDual_symm_apply] using
    h ((InnerProductSpace.toDual ℂ CellL2).symm L)

/-- The cell curl graph is closed under simultaneous weak limits of the
field and its curl. Each identity follows by bounded scalar tests of one mode. -/
protected theorem CellCurl.of_weak_tendsto {a : ℝ} {k : Wave} {u c : ℕ → CellL2}
    {v d : CellL2} (h : ∀ i, CellCurl a k (u i) (c i))
    (hu : ∀ w : CellL2, Tendsto (fun i => inner ℂ w (u i)) atTop (𝓝 (inner ℂ w v)))
    (hc : ∀ w : CellL2, Tendsto (fun i => inner ℂ w (c i)) atTop (𝓝 (inner ℂ w d))) :
    CellCurl a k v d := by
  intro n
  let q := wave a k n
  let w := curl q (v n) - d n
  let L := (innerSL ℂ w).comp ((curlL q).comp (modeL n))
  let M := (innerSL ℂ w).comp (modeL n)
  have he : ∀ i, L (u i) = M (c i) :=
    fun i => congrArg (inner ℂ w) (h i n)
  have hlim := tendsto_nhds_unique_of_eventuallyEq
    (tendsto_cellFunctional_of_weak hu L) (tendsto_cellFunctional_of_weak hc M)
    (Eventually.of_forall he)
  change inner ℂ w (curl q (v n)) = inner ℂ w (d n) at hlim
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℂ).mp
  change inner ℂ w (curl q (v n) - d n) = 0
  rw [inner_sub_right, hlim, sub_self]

end Maxwell.Fiber
