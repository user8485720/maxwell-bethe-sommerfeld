import Maxwell.ElectricDerivatives

/-! # Leibniz rule on the electric cell Sobolev space -/

noncomputable section
namespace Maxwell.Fiber

open Filter Set MeasureTheory
open scoped Topology BoundedContinuousFunction ContDiff

local instance electricMaterialDerivativeMeasureSpaceUnitAddCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance electricMaterialDerivativeHaarUnitAddCircle : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000

private theorem norm_diagonalMaterial_apply_le_of_bound {T : ℝ} (hT : T ≠ 0)
    (b : Axis → Bloch.Space →ᵇ ℝ) (hp : ∀ i, Bloch.Periodic T (fun x => (b i x : ℂ)))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i x, |b i x| ≤ C) (u : CellL2) :
    ‖diagonalMaterial hT b hp u‖ ≤ C * ‖u‖ := by
  rw [← cellFourier.norm_map (diagonalMaterial hT b hp u), ← cellFourier.norm_map u]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [diagonalMaterial_ae hT b hp u] with q hq
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [hq i, ← mul_pow, norm_mul]
  refine pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ 2
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  simpa only [materialOnTorus_projection, Complex.norm_real, Real.norm_eq_abs] using hb i x

private theorem tends_diagonalMaterial_of_bounded_pointwise {T : ℝ} (hT : T ≠ 0)
    (b : ℝ → Axis → Bloch.Space →ᵇ ℝ) (bd : Axis → Bloch.Space →ᵇ ℝ)
    (hp : ∀ t i, Bloch.Periodic T (fun x => (b t i x : ℂ)))
    (hd : ∀ i, Bloch.Periodic T (fun x => (bd i x : ℂ)))
    {C : ℝ} (hb : ∀ t i x, |b t i x| ≤ C) (hb' : ∀ i x, |bd i x| ≤ C)
    (hlim : ∀ i x, Tendsto (fun t => b t i x) (𝓝[≠] (0 : ℝ)) (𝓝 (bd i x)))
    (u : CellL2) :
    Tendsto (fun t => diagonalMaterial hT (b t) (hp t) u) (𝓝[≠] (0 : ℝ))
      (𝓝 (diagonalMaterial hT bd hd u)) := by
  let v := cellFourier u
  let A (t : ℝ) := diagonalMaterial hT (b t) (hp t)
  let B := diagonalMaterial hT bd hd
  let a (t : ℝ) (i : Axis) := materialOnTorus hT (b t i) (hp t i)
  let c (i : Axis) := materialOnTorus hT (bd i) (hd i)
  let F (t : ℝ) (q : Bloch.BrillouinTorus) : ℝ :=
    ∑ i : Axis, ‖(a t i q - c i q) * v q i‖ ^ 2
  have hv : Integrable (fun q : Bloch.BrillouinTorus => ‖v q‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp v).1).mp (Lp.memLp v)
  have hF (t : ℝ) : AEStronglyMeasurable (F t) (volume : Measure Bloch.BrillouinTorus) := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    have hv' : AEStronglyMeasurable (fun q => v q i) (volume : Measure Bloch.BrillouinTorus) :=
      (PiLp.continuous_apply 2 (fun _ : Axis => ℂ) i).comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)
    exact (((a t i).continuous.sub (c i).continuous).aestronglyMeasurable.mul hv').norm.pow 2
  have hdom (t : ℝ) (q : Bloch.BrillouinTorus) : ‖F t q‖ ≤ (2 * C)^2 * ‖v q‖^2 := by
    rw [Real.norm_of_nonneg (by dsimp only [F]; positivity), EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity) _ 2
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
    have h₁ : ‖a t i (cellProjection T x)‖ ≤ C := by
      simpa only [a, materialOnTorus_projection, Complex.norm_real, Real.norm_eq_abs] using hb t i x
    have h₂ : ‖c i (cellProjection T x)‖ ≤ C := by
      simpa only [c, materialOnTorus_projection, Complex.norm_real, Real.norm_eq_abs] using hb' i x
    exact (norm_sub_le _ _).trans (by linarith)
  have hpoint (q : Bloch.BrillouinTorus) :
      Tendsto (fun t => F t q) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
    have hs (i : Axis) : Tendsto (fun t => ‖(a t i (cellProjection T x) -
        c i (cellProjection T x)) * v (cellProjection T x) i‖^2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hcast : Tendsto (fun t => a t i (cellProjection T x)) (𝓝[≠] (0 : ℝ))
          (𝓝 (c i (cellProjection T x))) := by
        simpa only [a, c, materialOnTorus_projection, Function.comp_def] using
          (Complex.continuous_ofReal.tendsto _).comp (hlim i x)
      simpa only [sub_self, zero_mul, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        ((hcast.sub (tendsto_const_nhds (x := c i (cellProjection T x)))).mul_const
          (v (cellProjection T x) i)).norm.pow 2
    simpa only [Finset.sum_const_zero, F] using tendsto_finset_sum (s := Finset.univ) (fun i _ => hs i)
  have hint : Tendsto (fun t => ∫ q, F t q) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ))
        (fun q => (2 * C)^2 * ‖v q‖^2) (Eventually.of_forall hF)
        (Eventually.of_forall fun t => ae_of_all _ (hdom t)) (hv.const_mul _) (ae_of_all _ hpoint)
  have heq (t : ℝ) : ‖A t u - B u‖^2 = ∫ q, F t q := by
    rw [← cellFourier.norm_map (A t u - B u), cellTorus_norm_sq, map_sub]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (cellFourier (A t u)) (cellFourier (B u)),
      diagonalMaterial_ae hT (b t) (hp t) u, diagonalMaterial_ae hT bd hd u] with q hsub hta htb
    rw [hsub, Pi.sub_apply, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    simp only [PiLp.sub_apply, show cellFourier (A t u) q i = a t i q * v q i from hta i,
      show cellFourier (B u) q i = c i q * v q i from htb i, sub_mul]
  have hnorm : Tendsto (fun t => Real.sqrt (‖A t u - B u‖ ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (by simpa only [heq] using hint)
  have hzero : Tendsto (fun t => A t u - B u) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hnorm)
  simpa only [sub_add_cancel, zero_add] using hzero.add (tendsto_const_nhds (x := B u))

private def materialDifference (T : ℝ) (b : Axis → Bloch.Space →ᵇ ℝ) (j : Axis) (t : ℝ)
    (i : Axis) : Bloch.Space →ᵇ ℝ :=
  t⁻¹ • ((b i).compContinuous ⟨fun x => x + (T * t) • Bloch.axisVector j,
    continuous_id.add continuous_const⟩ - b i)

private theorem materialDifference_apply (T : ℝ) (b : Axis → Bloch.Space →ᵇ ℝ) (j : Axis) (t : ℝ)
    (i : Axis) (x : Bloch.Space) :
    materialDifference T b j t i x =
      t⁻¹ * (b i (x + (T * t) • Bloch.axisVector j) - b i x) := rfl

private theorem materialDifference_periodic {T : ℝ} {b : Axis → Bloch.Space →ᵇ ℝ}
    (hp : ∀ i, Bloch.Periodic T (fun x => (b i x : ℂ))) (j : Axis) (t : ℝ) (i : Axis) :
    Bloch.Periodic T (fun x => (materialDifference T b j t i x : ℂ)) := by
  intro n x
  have h (y : Bloch.Space) : b i (y + Bloch.latticeVector T n) = b i y :=
    Complex.ofReal_injective (hp i n y)
  simp only [materialDifference_apply, add_right_comm x (Bloch.latticeVector T n), h]

private theorem project_material_translate {T : ℝ} (hT : T ≠ 0) (j : Axis)
    (x : Bloch.Space) (t : ℝ) :
    cellProjection T (x + (T * t) • Bloch.axisVector j) =
      cellProjection T x + cellOffset j t := by
  funext i
  simp only [cellProjection, cellOffset, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_div, AddCircle.coe_add]
  congr 2
  field_simp

private theorem diagonalMaterial_difference_identity {T : ℝ} (hT : T ≠ 0)
    (b : Axis → Bloch.Space →ᵇ ℝ) (hp : ∀ i, Bloch.Periodic T (fun x => (b i x : ℂ)))
    (j : Axis) (t : ℝ) (u : CellL2) :
    cellDifference j t (diagonalMaterial hT b hp u) -
      diagonalMaterial hT b hp (cellDifference j t u) =
      diagonalMaterial hT (materialDifference T b j t) (materialDifference_periodic hp j t)
        (cellTranslate (cellOffset j t) u) := by
  let A := diagonalMaterial hT b hp
  let s := cellOffset j t
  let V := cellTranslate s u
  let W := diagonalMaterial hT (materialDifference T b j t) (materialDifference_periodic hp j t) V
  have hlin : cellDifference j t (A u) - A (cellDifference j t u) =
      (t : ℂ)⁻¹ • (cellTranslate s (A u) - A V) := by
    simp only [cellDifference, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, map_smul, map_sub, V, s, smul_sub]
    abel
  change cellDifference j t (A u) - A (cellDifference j t u) = W
  rw [hlin]
  apply cellFourier.injective
  rw [map_smul, map_sub]
  apply Lp.ext
  have hshift : ∀ᵐ q ∂volume, ∀ i, cellFourier (A u) (q + s) i =
      materialOnTorus hT (b i) (hp i) (q + s) * cellFourier u (q + s) i :=
    (measurePreserving_add_right (volume : Measure Bloch.BrillouinTorus) s).quasiMeasurePreserving.tendsto_ae.eventually
      (diagonalMaterial_ae hT b hp u)
  let X := cellFourier (cellTranslate s (A u))
  let Y := cellFourier (A V)
  change ∀ᵐ q ∂volume, ((t : ℂ)⁻¹ • (X - Y)) q = cellFourier W q
  filter_upwards [Lp.coeFn_smul ((t : ℂ)⁻¹) (X - Y), Lp.coeFn_sub X Y,
    cellTranslate_ae s (A u), cellTranslate_ae s u, hshift, diagonalMaterial_ae hT b hp V,
    diagonalMaterial_ae hT (materialDifference T b j t) (materialDifference_periodic hp j t) V]
    with q hsm hsub hx hv htr hy hw
  apply PiLp.ext
  intro i
  rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply, PiLp.smul_apply, PiLp.sub_apply]
  change (t : ℂ)⁻¹ * (cellFourier (cellTranslate s (A u)) q i - cellFourier (A V) q i) = cellFourier W q i
  rw [hx, htr i, show cellFourier (A V) q i = _ from hy i,
    show cellFourier W q i = _ from hw i]
  change (t : ℂ)⁻¹ * (materialOnTorus hT (b i) (hp i) (q + s) * cellFourier u (q + s) i -
    materialOnTorus hT (b i) (hp i) q * cellFourier (cellTranslate s u) q i) =
    materialOnTorus hT (materialDifference T b j t i) (materialDifference_periodic hp j t i) q *
      cellFourier (cellTranslate s u) q i
  rw [← hv, ← sub_mul]
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  change (t : ℂ)⁻¹ * ((materialOnTorus hT (b i) (hp i) (cellProjection T x + cellOffset j t) -
    materialOnTorus hT (b i) (hp i) (cellProjection T x)) * _) = _
  rw [← project_material_translate hT j x t]
  simp only [materialOnTorus_projection, materialDifference_apply, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_inv, mul_assoc]

private theorem tendsto_cellTranslate_sub {u : CellL2} (hu : CellH1 u) (j : Axis) :
    Tendsto (fun t => cellTranslate (cellOffset j t) u - u) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have heq : (fun t => (t : ℂ) • cellDifference j t u) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun t => cellTranslate (cellOffset j t) u - u) := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with t ht
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [cellDifference, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ ht', one_smul]
  have hscalar : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa only [zero_smul] using (hscalar.smul (tendsto_cellDifference_cellDerivative hu j)).congr' heq

/-- The derivative of physical diagonal multiplication is governed by the
usual product rule on the weak cell Sobolev domain. The input derivatives
are given along fractional coordinate lines. -/
theorem cellDerivative_diagonalMaterial {T : ℝ} (hT : T ≠ 0)
    (b : Axis → Bloch.Space →ᵇ ℝ) (hp : ∀ i, Bloch.Periodic T (fun x => (b i x : ℂ)))
    (bd : Axis → Axis → Bloch.Space →ᵇ ℝ)
    (hd : ∀ j i, Bloch.Periodic T (fun x => (bd j i x : ℂ)))
    (hder : ∀ (i j : Axis) (x : Bloch.Space),
      HasDerivAt (fun t : ℝ => b i (x + (T * t) • Bloch.axisVector j)) (bd j i x) 0)
    {C : ℝ} (hC : 0 ≤ C) (hLip : ∀ (i j : Axis) (x : Bloch.Space) (t : ℝ),
      |b i (x + (T * t) • Bloch.axisVector j) - b i x| ≤ C * |t|)
    {u : CellL2} (hu : CellH1 u) :
    ∃ hAu : CellH1 (diagonalMaterial hT b hp u), ∀ j,
      cellDerivative hAu j = diagonalMaterial hT b hp (cellDerivative hu j) +
        diagonalMaterial hT (bd j) (hd j) u := by
  have hAu := cellH1_clm_of_commutator_bound (diagonalMaterial hT b hp) hu hC
    (fun j t ht => diagonalMaterial_diff_commutator_le hT b hp hC hLip j t ht u)
  refine ⟨hAu, cellDerivative_leibniz_of_commutator_limit _ hu hAu
    (fun j => diagonalMaterial hT (bd j) (hd j) u) ?_⟩
  intro j
  let Q (t : ℝ) := diagonalMaterial hT (materialDifference T b j t) (materialDifference_periodic hp j t)
  let V (t : ℝ) := cellTranslate (cellOffset j t) u
  have hbound (t : ℝ) (i : Axis) (x : Bloch.Space) : |materialDifference T b j t i x| ≤ C := by
    by_cases ht : t = 0
    · simp [ht, materialDifference_apply, hC]
    rw [materialDifference_apply, abs_mul, abs_inv]
    refine (mul_le_mul_of_nonneg_left (hLip i j x t) (inv_nonneg.mpr (abs_nonneg t))).trans_eq ?_
    rw [mul_comm C |t|, ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr ht).ne', one_mul]
  have hlim (i : Axis) (x : Bloch.Space) :
      Tendsto (fun t => materialDifference T b j t i x) (𝓝[≠] (0 : ℝ)) (𝓝 (bd j i x)) := by
    simpa only [materialDifference_apply, zero_add, mul_zero, zero_smul, add_zero, smul_eq_mul]
      using (hder i j x).tendsto_slope_zero
  have hbd (i : Axis) (x : Bloch.Space) : |bd j i x| ≤ C :=
    le_of_tendsto (hlim i x).abs (Eventually.of_forall fun t => hbound t i x)
  have h1 : Tendsto (fun t => Q t u) (𝓝[≠] (0 : ℝ)) (𝓝 (diagonalMaterial hT (bd j) (hd j) u)) :=
    tends_diagonalMaterial_of_bounded_pointwise hT (materialDifference T b j) (bd j)
      (materialDifference_periodic hp j) (hd j) hbound hbd hlim u
  have h2 : Tendsto (fun t => Q t (V t - u)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have hzero : Tendsto (fun t => C * ‖V t - u‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using (tendsto_cellTranslate_sub hu j).norm.const_mul C
    exact squeeze_zero (fun _ => norm_nonneg _) (fun t =>
      norm_diagonalMaterial_apply_le_of_bound hT _ _ hC (hbound t) _) hzero
  have hf : Tendsto (fun t => Q t (V t)) (𝓝[≠] (0 : ℝ)) (𝓝 (diagonalMaterial hT (bd j) (hd j) u)) := by
    simpa only [map_sub, sub_add_cancel, zero_add] using h2.add h1
  simpa only [diagonalMaterial_difference_identity hT b hp j] using hf

/-- All fractional derivatives of a smooth periodic diagonal coefficient are
again smooth bounded periodic coefficients. -/
theorem smooth_diagonalMaterial_derivatives {T : ℝ} (hT : T ≠ 0)
    (b : Axis → Bloch.Space →ᵇ ℝ) (hp : ∀ i, Bloch.Periodic T (fun x => (b i x : ℂ)))
    (hs : ∀ i, ContDiff ℝ ∞ (b i : Bloch.Space → ℝ)) :
    ∃ bd : Axis → Axis → Bloch.Space →ᵇ ℝ,
      (∀ j i, Bloch.Periodic T (fun x => (bd j i x : ℂ))) ∧
      (∀ j i, ContDiff ℝ ∞ (bd j i : Bloch.Space → ℝ)) ∧
      ∀ (i j : Axis) (x : Bloch.Space), HasDerivAt
        (fun t : ℝ => b i (x + (T * t) • Bloch.axisVector j)) (bd j i x) 0 := by
  let f (j i : Axis) (x : Bloch.Space) :=
    T * fderiv ℝ (b i : Bloch.Space → ℝ) x (Bloch.axisVector j)
  have hSmooth (j i : Axis) : ContDiff ℝ ∞ (f j i) := by
    exact contDiff_const.mul (((hs i).contDiff_fderiv_apply (m := ∞) (by simp)).comp
      (contDiff_id.prodMk contDiff_const))
  have hperiodic (j i : Axis) : Bloch.Periodic T (fun x => (f j i x : ℂ)) := by
    intro n x
    have heq : (fun y => b i (y + Bloch.latticeVector T n)) = (b i : Bloch.Space → ℝ) := by
      funext y
      exact Complex.ofReal_injective (hp i n y)
    simp only [f, ← fderiv_comp_add_right (Bloch.latticeVector T n), heq]
  have hbounded (j i : Axis) : ∃ C : ℝ, ∀ x, ‖f j i x‖ ≤ C := by
    let g := descendCell hT (hperiodic j i) (Complex.continuous_ofReal.comp (hSmooth j i).continuous)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
    refine ⟨C, fun x => ?_⟩
    simpa only [g, descendCell_projection, Complex.norm_real] using
      hC (cellProjection T x) (Set.mem_univ _)
  choose C hC using hbounded
  let bd (j i : Axis) := BoundedContinuousFunction.ofNormedAddCommGroup (f j i)
    (hSmooth j i).continuous (C j i) (hC j i)
  refine ⟨bd, hperiodic, hSmooth, fun i j x => ?_⟩
  let e := Bloch.axisVector j
  have hsPath : HasDerivAt (fun t : ℝ => x + (T * t) • e) (T • e) 0 := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id (0 : ℝ)).const_mul T).smul_const e).const_add x
  have hl := (((hs i).differentiable (by simp)) (x + (T * 0) • e)).hasFDerivAt.comp_hasDerivAt 0 hsPath
  simpa only [bd, BoundedContinuousFunction.coe_ofNormedAddCommGroup, f, e, mul_zero,
    zero_smul, add_zero, map_smul, smul_eq_mul] using hl

end Maxwell.Fiber
