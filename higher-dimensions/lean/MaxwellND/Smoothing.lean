import MaxwellND.GapTransfer
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A.e. smoothing of bounded elliptic scalar cell materials preserves complete
positive cell gaps. The material may have jump discontinuities before smoothing. -/
noncomputable section
namespace MaxwellND.Cell
open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal
local instance smoothingCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {n : ℕ}

private theorem torus_norm_sq (u : TorusField n (Fin n)) :
    ‖u‖^2 = ∫ x, ‖u x‖^2 := by
  calc
    _ = (inner ℂ u u).re := (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
    _ = ∫ x, (inner ℂ (u x) (u x)).re := by
      rw [L2.inner_def]
      exact (integral_re (L2.integrable_inner (𝕜 := ℂ) u u)).symm
    _ = _ := integral_congr_ae (.of_forall fun _ => inner_self_eq_norm_sq (𝕜 := ℂ) _)

theorem scalarMaterial_strong_of_ae {a : ℕ → Torus n → ℝ} {b : Torus n → ℝ} {M : ℝ}
    (ha : ∀ j, AEMeasurable (a j) volume) (hb : AEMeasurable b volume)
    (hau : ∀ j, ∀ᵐ x ∂volume, |a j x| ≤ M) (hbu : ∀ᵐ x ∂volume, |b x| ≤ M)
    (hconv : ∀ᵐ x ∂volume, Tendsto (fun j => a j x) atTop (𝓝 (b x))) (u : Electric n) :
    Tendsto (fun j => scalarMaterial (a j) (ha j) (hau j) u) atTop (𝓝 (scalarMaterial b hb hbu u)) := by
  let F := cellFourier n (Fin n)
  let v := F u
  let w (j : ℕ) := F (scalarMaterial (a j) (ha j) (hau j) u - scalarMaterial b hb hbu u)
  have hw (j : ℕ) : w j =ᵐ[volume] (fun x => ((a j x : ℂ) - b x) • v x) := by
    simp only [w, map_sub]
    filter_upwards [Lp.coeFn_sub (F (scalarMaterial (a j) (ha j) (hau j) u)) (F (scalarMaterial b hb hbu u)),
      scalarMaterial_ae (a j) (ha j) (hau j) u, scalarMaterial_ae b hb hbu u] with x hx hj h
    simp only [hx, Pi.sub_apply, sub_smul, F, v] at *
    rw [hj, h]
  have hdom (j : ℕ) : ∀ᵐ x ∂volume, ‖‖w j x‖^2‖ ≤ (2*M)^2 * ‖v x‖^2 := by
    filter_upwards [hw j, hau j, hbu] with x hx hxj hxb
    have hd : ‖(a j x : ℂ) - b x‖ ≤ 2*M := (norm_sub_le _ _).trans (by
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]; linarith)
    rw [Real.norm_of_nonneg (sq_nonneg _), hx, norm_smul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) 2
  have hzero : ∀ᵐ x ∂volume, Tendsto (fun j => ‖w j x‖^2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hconv, ae_all_iff.mpr hw] with x hx hwx
    have hcx := (Complex.continuous_ofReal.tendsto (b x)).comp hx
    have ht : Tendsto (fun j => ((a j x : ℂ)-b x) • v x) atTop (𝓝 (0 : ElectricMode n)) := by
      simpa using (hcx.sub (tendsto_const_nhds (x := (b x : ℂ)))).smul (tendsto_const_nhds (x := v x))
    have hw' := ht.congr (fun j => (hwx j).symm)
    simpa using hw'.norm.pow 2
  have hbound : Integrable (fun x => (2*M)^2 * ‖v x‖^2) volume :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp v).1).mp (Lp.memLp v)).const_mul _
  have hi : Tendsto (fun j => ∫ x, ‖w j x‖^2) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun x => (2*M)^2 * ‖v x‖^2)
      (fun j => (Lp.aestronglyMeasurable (w j)).norm.pow 2) hbound hdom hzero
  simp_rw [← torus_norm_sq] at hi
  have hs := (Real.continuous_sqrt.tendsto 0).comp hi
  change Tendsto (fun j => Real.sqrt (‖w j‖^2)) atTop (𝓝 (Real.sqrt 0)) at hs
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simpa only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, w,
    LinearIsometryEquiv.norm_map] using hs

/-- Strong multiplier convergence admits zero electric and flux correctors. -/
theorem hasMovingCellCorrectors_of_strong (Aₙ : ℕ → Electric n →L[ℂ] Electric n)
    (A : Electric n →L[ℂ] Electric n) (k : ℕ → Symbol.Wavevector n)
    (h : ∀ w, Tendsto (fun j => Aₙ j w) atTop (𝓝 (A w))) : HasMovingCellCorrectors k Aₙ A := by
  intro q v
  let w : Electric n := lp.single 2 q v
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, ?_, ⟨0, fun _ => by simp⟩, ?_,
    tendsto_const_nhds, ?_⟩
  · intro j i
    exact map_zero _
  · intro j
    exact ⟨fun _ _ _ => (neg_zero : -(0 : ℂ) = 0).symm, fun _ => map_zero _⟩
  · simpa using (h w).sub (tendsto_const_nhds (x := A w))

theorem eventually_noPair_of_scalar_smoothing {a : ℕ → Torus n → ℝ} {c : Torus n → ℝ}
    {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (ha : ∀ j, AEMeasurable (a j) volume) (hc : AEMeasurable c volume)
    (hlo : ∀ j, ∀ᵐ x ∂volume, m ≤ a j x)
    (hau : ∀ j, ∀ᵐ x ∂volume, |a j x| ≤ M) (hcu : ∀ᵐ x ∂volume, |c x| ≤ M)
    (hconv : ∀ᵐ x ∂volume, Tendsto (fun j => a j x) atTop (𝓝 (c x)))
    {K : Set (Symbol.Wavevector n)} (hK : IsCompact K) {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r)
    (hex : ∀ k ∈ K, ∀ z ∈ Icc l r, ∀ B E, Pair k (scalarMaterial c hc hcu) z B E → B=0 ∧ E=0) :
    ∀ᶠ j in atTop, ∀ k ∈ K, ∀ z ∈ Icc l r, ∀ B E,
      Pair k (scalarMaterial (a j) (ha j) (hau j)) z B E → B=0 ∧ E=0 := by
  let A j := scalarMaterial (a j) (ha j) (hau j)
  have hs j : IsSelfAdjoint (A j) := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (scalarMaterial_symmetric _ _ _)
  apply eventually_noPair_of_moving_cellCorrectors A (scalarMaterial c hc hcu) hm
    (fun j => norm_scalarMaterial_le _ _ _ hM) _ hs _ hK hl hlr _ hex
  · intro j w
    have he : inner ℂ (A j w) w = inner ℂ w (A j w) := (hs j).isSymmetric w w
    rw [he]
    exact scalarMaterial_coercive _ (ha j) (hau j) (hlo j) w
  · exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (scalarMaterial_symmetric _ _ _)
  · intro ι hι k _
    apply hasMovingCellCorrectors_of_strong
    exact fun w => (scalarMaterial_strong_of_ae ha hc hau hcu hconv w).comp hι
end MaxwellND.Cell
