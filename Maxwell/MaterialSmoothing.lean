import Maxwell.CellMaterial
import Maxwell.FiberStability
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong convergence of the cell dielectric multiplier under `L¹` approximation -/

noncomputable section

namespace Maxwell.Fiber

open Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction

local instance materialSmoothingMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private theorem tendsto_cellTorus_of_bounded_products
    {a : ℕ → Bloch.BrillouinTorus → ℂ} {b : Bloch.BrillouinTorus → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ n q, ‖a n q‖ ≤ M) (hb : ∀ q, ‖b q‖ ≤ M)
    (hconv : TendstoInMeasure volume a atTop b) (v : CellTorusL2)
    {f : ℕ → CellTorusL2} {g : CellTorusL2}
    (hf : ∀ n, f n =ᵐ[volume] (fun q => a n q • v q))
    (hg : g =ᵐ[volume] (fun q => b q • v q)) :
    Tendsto f atTop (𝓝 g) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, _, hms⟩ := (hconv.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  let w (n : ℕ) := f (ns (ms n)) - g
  have hw (n : ℕ) : w n =ᵐ[volume] (fun x => (a (ns (ms n)) x - b x) • v x) := by
    filter_upwards [Lp.coeFn_sub (f (ns (ms n))) g, hf (ns (ms n)), hg] with x hsub hfx hgx
    simp only [w, sub_smul, hsub, Pi.sub_apply, hfx, hgx]
  have hnorm (n : ℕ) : ∀ᵐ x ∂volume, ‖‖w n x‖ ^ 2‖ ≤ (2 * M)^2 * ‖v x‖ ^ 2 := by
    filter_upwards [hw n] with x hx
    have hdiff : ‖a (ns (ms n)) x - b x‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith [ha (ns (ms n)) x, hb x])
    have hp : ‖w n x‖ ≤ 2 * M * ‖v x‖ := by
      rw [hx, norm_smul]
      exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mpr hp
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n => ‖w n x‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hms, ae_all_iff.mpr hw] with x hx hwp
    have hs : Tendsto (fun n => (a (ns (ms n)) x - b x) • v x) atTop (𝓝 (0 : Polarization)) := by
      simpa using (hx.sub (tendsto_const_nhds (x := b x))).smul (tendsto_const_nhds (x := v x))
    have hwx : Tendsto (fun n => w n x) atTop (𝓝 (0 : Polarization)) :=
      hs.congr fun n => (hwp n).symm
    simpa using hwx.norm.pow 2
  have hbound : Integrable (fun x => (2 * M)^2 * ‖v x‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp v).1).mp (Lp.memLp v)).const_mul _
  have hI : Tendsto (fun n => ∫ x, ‖w n x‖ ^ 2 ∂volume) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun x => (2 * M)^2 * ‖v x‖ ^ 2)
      (fun n => (Lp.aestronglyMeasurable (w n)).norm.pow 2) hbound hnorm hlim
  simp_rw [← cellTorus_norm_sq] at hI
  have hs := (Real.continuous_sqrt.tendsto 0).comp hI
  change Tendsto (fun n => Real.sqrt (‖w n‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at hs
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, w] using hs

/-- Uniformly bounded cell coefficients converging in torus `L¹` give strongly
convergent cell multipliers on every fixed Fourier vector. -/
theorem tendsto_cellMaterial_of_l1 {T : ℝ} (hT : T ≠ 0)
    (ε : ℕ → Maxwell.Space →ᵇ ℝ) (b : Maxwell.Space →ᵇ ℝ)
    (hp : ∀ n, Bloch.Periodic T (fun x => (ε n x : ℂ)))
    (hpb : Bloch.Periodic T (fun x => (b x : ℂ))) {M : ℝ}
    (hε : ∀ n, ‖ε n‖ ≤ M) (hb : ‖b‖ ≤ M)
    (hconv : Tendsto (fun n => eLpNorm
      (fun q => materialOnTorus hT (ε n) (hp n) q - materialOnTorus hT b hpb q) 1 volume)
      atTop (𝓝 0)) (u : CellL2) :
    Tendsto (fun n => cellMaterial hT (ε n) (hp n) u) atTop
      (𝓝 (cellMaterial hT b hpb u)) := by
  let a (n : ℕ) := materialOnTorus hT (ε n) (hp n)
  let d := materialOnTorus hT b hpb
  have hmeasure : TendstoInMeasure volume (fun n q => a n q) atTop d :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (fun n => (a n).continuous.aestronglyMeasurable) d.continuous.aestronglyMeasurable hconv
  have ht := tendsto_cellTorus_of_bounded_products ((norm_nonneg b).trans hb)
    (fun n q => (norm_materialOnTorus_le hT (ε n) (hp n) q).trans (hε n))
    (fun q => (norm_materialOnTorus_le hT b hpb q).trans hb) hmeasure (cellFourier u)
    (fun n => cellMaterial_ae hT (ε n) (hp n) u) (cellMaterial_ae hT b hpb u)
  have h := (cellFourier.symm.continuous.tendsto _).comp ht
  change Tendsto (fun n => cellFourier.symm (cellFourier (cellMaterial hT (ε n) (hp n) u)))
    atTop (𝓝 (cellFourier.symm (cellFourier (cellMaterial hT b hpb u)))) at h
  simpa only [LinearIsometryEquiv.symm_apply_apply] using h

/-- A nonnegative physical dielectric bounded by `M` induces a cell operator bounded by `M`. -/
theorem norm_cellMaterial_le_of_pointwise {T : ℝ} (hT : T ≠ 0)
    (ε : Maxwell.Space →ᵇ ℝ) (hp : Bloch.Periodic T (fun x => (ε x : ℂ))) {M : ℝ}
    (hlo : ∀ x, 0 ≤ ε x) (hhi : ∀ x, ε x ≤ M) : ‖cellMaterial hT ε hp‖ ≤ M :=
  (norm_cellMaterial_le hT ε hp).trans <| BoundedContinuousFunction.norm_le_of_nonempty.mpr
    fun x => by simpa only [Real.norm_of_nonneg (hlo x)] using hhi x

/-- The pointwise reciprocal of the physical coefficient on the unit torus. -/
def materialReciprocalOnTorus {T : ℝ} (hT : T ≠ 0)
    (ε : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic T (fun x => (ε x : ℂ))) :
    Bloch.BrillouinTorus → ℝ :=
  fun q => (materialOnTorus hT ε hp q).re⁻¹

theorem materialReciprocalOnTorus_aemeasurable {T : ℝ} (hT : T ≠ 0)
    (ε : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic T (fun x => (ε x : ℂ))) :
    AEMeasurable (materialReciprocalOnTorus hT ε hp) volume :=
  ((Complex.continuous_re.comp (materialOnTorus hT ε hp).continuous).measurable.inv).aemeasurable

@[simp] theorem materialReciprocalOnTorus_projection {T : ℝ} (hT : T ≠ 0)
    (ε : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic T (fun x => (ε x : ℂ))) (x : Bloch.Space) :
    materialReciprocalOnTorus hT ε hp (cellProjection T x) = (ε x)⁻¹ := by
  simp [materialReciprocalOnTorus]

theorem inv_le_materialReciprocalOnTorus {T : ℝ} (hT : T ≠ 0)
    (ε : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic T (fun x => (ε x : ℂ))) {M : ℝ}
    (hlo : ∀ x, 0 < ε x) (hhi : ∀ x, ε x ≤ M) :
    ∀ᵐ q ∂volume, M⁻¹ ≤ materialReciprocalOnTorus hT ε hp q := by
  refine Filter.Eventually.of_forall fun q => ?_
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  rw [materialReciprocalOnTorus_projection]
  exact inv_anti₀ (hlo x) (hhi x)

theorem materialReciprocalOnTorus_le_inv {T : ℝ} (hT : T ≠ 0)
    (ε : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic T (fun x => (ε x : ℂ))) {m : ℝ}
    (hm : 0 < m) (hlo : ∀ x, m ≤ ε x) :
    ∀ᵐ q ∂volume, materialReciprocalOnTorus hT ε hp q ≤ m⁻¹ := by
  refine Filter.Eventually.of_forall fun q => ?_
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  rw [materialReciprocalOnTorus_projection]
  exact inv_anti₀ hm (hlo x)

/-- Reciprocal multiplication of the reciprocal dielectric agrees with physical
material multiplication in cell Fourier coordinates. -/
theorem cellMaterial_eq_conjugateReciprocal {T : ℝ} (hT : T ≠ 0)
    (ε : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic T (fun x => (ε x : ℂ))) {m : ℝ}
    (hm : 0 < m) (hl : ∀ᵐ q ∂volume, m ≤ materialReciprocalOnTorus hT ε hp q) :
    cellMaterial hT ε hp =
      conjugateReciprocal cellFourier (materialReciprocalOnTorus hT ε hp)
        (materialReciprocalOnTorus_aemeasurable hT ε hp) hm hl := by
  apply ContinuousLinearMap.ext
  intro u
  apply cellFourier.injective
  let r := materialReciprocalOnTorus hT ε hp
  let v := l2ReciprocalMultiplier r (materialReciprocalOnTorus_aemeasurable hT ε hp) hm hl
    (cellFourier u)
  change cellFourier (cellMaterial hT ε hp u) = cellFourier (cellFourier.symm v)
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  filter_upwards [cellMaterial_ae hT ε hp u,
    l2ReciprocalMultiplier_ae r (materialReciprocalOnTorus_aemeasurable hT ε hp) hm hl
      (cellFourier u)] with q hu hv
  change v q = _ at hv
  rw [hu, hv]
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  simp [r, ← Complex.ofReal_inv]

end Maxwell.Fiber
