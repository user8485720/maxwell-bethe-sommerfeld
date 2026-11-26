import Maxwell.CurlCore
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Compactly supported smooth tests form a core for weak curl -/

noncomputable section
namespace Maxwell

open Filter MeasureTheory Set
open scoped Topology ContDiff ENNReal BoundedContinuousFunction

set_option maxHeartbeats 600000

private def baseCutoff : ContDiffBump (0 : Space) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private def cutoffScale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem cutoffScale_pos (n : ℕ) : 0 < cutoffScale n :=
  inv_pos.mpr (by positivity)

private theorem cutoffScale_le_one (n : ℕ) : cutoffScale n ≤ 1 := by
  unfold cutoffScale
  rw [inv_le_one₀ (by positivity)]
  exact le_add_of_nonneg_left (by positivity)

private def cutoff (n : ℕ) : Space → ℝ := baseCutoff ∘ fun x : Space => cutoffScale n • x

private theorem cutoff_smooth (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutoff n) :=
  baseCutoff.contDiff.comp (contDiff_const_smul (cutoffScale n))

private theorem cutoff_support (n : ℕ) : HasCompactSupport (cutoff n) :=
  baseCutoff.hasCompactSupport.comp_homeomorph
    (Homeomorph.smulOfNeZero _ (cutoffScale_pos n).ne')

private def cutoffTest (n : ℕ) (f : Test) : Test :=
  ((cutoff_support n).smul_right (f' := (f : Space → ℂ))).toSchwartzMap
    ((cutoff_smooth n).smul (f.smooth ⊤))

private theorem cutoffTest_support (n : ℕ) (f : Test) :
    HasCompactSupport (cutoffTest n f : Space → ℂ) :=
  (cutoff_support n).smul_right

private theorem cutoff_abs_sub_one (n : ℕ) (x : Space) : |cutoff n x - 1| ≤ 1 := by
  have hl : 0 ≤ cutoff n x := baseCutoff.nonneg
  have hu : cutoff n x ≤ 1 := baseCutoff.le_one
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith

private theorem eventually_cutoff_locally_one (x : Space) :
    ∀ᶠ n : ℕ in atTop, cutoff n =ᶠ[𝓝 x] 1 := by
  have hN : ∀ᶠ n : ℕ in atTop, ‖x‖ ≤ (n : ℝ) :=
    tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) ‖x‖
  filter_upwards [hN] with n hn
  have hball : cutoffScale n • x ∈ Metric.ball (0 : Space) baseCutoff.rIn := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (cutoffScale_pos n)]
    change ((n : ℝ) + 1)⁻¹ * ‖x‖ < 1
    rw [← div_eq_inv_mul, div_lt_one (by positivity)]
    linarith
  exact (baseCutoff.eventuallyEq_one_of_mem_ball hball).comp_tendsto
    (continuous_const_smul (cutoffScale n)).continuousAt

private theorem cutoff_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ x : Space, ‖fderiv ℝ (cutoff n) x‖ ≤ C := by
  have hcont : Continuous (fun x : Space => ‖fderiv ℝ (baseCutoff : Space → ℝ) x‖) :=
    (baseCutoff.contDiff.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).norm
  obtain ⟨x₀, hx₀⟩ := hcont.exists_forall_ge_of_hasCompactSupport
    (baseCutoff.hasCompactSupport.fderiv (𝕜 := ℝ)).norm
  refine ⟨‖fderiv ℝ (baseCutoff : Space → ℝ) x₀‖, norm_nonneg _, fun n x => ?_⟩
  have hdiff : DifferentiableAt ℝ (fun x : Space => cutoffScale n • x) x :=
    show DifferentiableAt ℝ (cutoffScale n • (id : Space → Space)) x from
      differentiableAt_id.const_smul _
  have hb : DifferentiableAt ℝ (baseCutoff : Space → ℝ) (cutoffScale n • x) :=
    (baseCutoff.contDiff.differentiable (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).differentiableAt
  unfold cutoff
  rw [fderiv_comp x hb hdiff]
  change ‖(fderiv ℝ (baseCutoff : Space → ℝ) (cutoffScale n • x)).comp
    (fderiv ℝ (cutoffScale n • (id : Space → Space)) x)‖ ≤ _
  rw [fderiv_const_smul differentiableAt_id, fderiv_id]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc
    _ ≤ ‖fderiv ℝ (baseCutoff : Space → ℝ) (cutoffScale n • x)‖ * 1 := by
      gcongr
      exact (norm_smul_le _ _).trans (by
        rw [Real.norm_eq_abs, abs_of_pos (cutoffScale_pos n)]
        exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (cutoffScale_pos n).le).trans
          (by simpa using cutoffScale_le_one n))
    _ ≤ _ := by simpa using hx₀ (cutoffScale n • x)

private theorem tendsto_scalar_toLp_of_domination (u : ℕ → Test) (f : Test)
    (g : Space → ℝ) (hg : MemLp g 2 volume)
    (hbound : ∀ n x, ‖u n x - f x‖ ≤ ‖g x‖)
    (heq : ∀ x, ∀ᶠ n : ℕ in atTop, u n x = f x) :
    Tendsto (fun n => (u n).toLp 2 volume) atTop (𝓝 (f.toLp 2 volume)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (u n : Space → ℂ))
    (fun n => (u n).memLp 2 volume) (f : Space → ℂ) (f.memLp 2 volume)).mpr
  have hfin : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume ≠ ⊤ := by
    intro htop
    have hk := hg.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at hk
    simp only [ENNReal.toReal_ofNat] at hk
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hk
    exact (lt_irrefl _ hk)
  have hdct : Tendsto (fun n => ∫⁻ x, ‖u n x - f x‖ₑ ^ (2 : ℝ) ∂volume)
      atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := (volume : Measure Space))]
    apply tendsto_lintegral_of_dominated_convergence (fun x => ‖g x‖ₑ ^ (2 : ℝ))
    · intro n
      exact (ENNReal.continuous_rpow_const.comp ((u n).continuous.sub f.continuous).enorm).measurable
    · intro n
      exact ae_of_all _ fun x =>
        ENNReal.rpow_le_rpow (by simpa only [enorm_le_iff_norm_le] using hbound n x) (by norm_num)
    · exact hfin
    · exact ae_of_all _ fun x => tendsto_const_nhds.congr' (by
        filter_upwards [heq x] with n hn
        simp [hn])
  simp only [eLpNorm_eq_lintegral_rpow_enorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), ENNReal.toReal_ofNat, Pi.sub_apply]
  simpa only [ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ))] using
    (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp hdct

private theorem cutoffTest_tendsto (f : Test) :
    Tendsto (fun n => (cutoffTest n f).toLp 2 volume) atTop (𝓝 (f.toLp 2 volume)) := by
  apply tendsto_scalar_toLp_of_domination _ f (fun x => ‖f x‖) ((f.memLp 2 volume).norm)
  · intro n x
    change ‖cutoff n x • f x - f x‖ ≤ ‖‖f x‖‖
    have hsub : cutoff n x • f x - f x = (cutoff n x - 1) • f x := by
      rw [sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, norm_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_abs_sub_one n x)
  · intro x
    filter_upwards [eventually_cutoff_locally_one x] with n h
    change cutoff n x • f x = f x
    rw [h.eq_of_nhds]
    exact one_smul ℝ _

private theorem partial_cutoffTest_tendsto (i : Fin 3) (f : Test) :
    Tendsto (fun n => (partialTest i (cutoffTest n f)).toLp 2 volume) atTop
      (𝓝 ((partialTest i f).toLp 2 volume)) := by
  obtain ⟨C, hC, hderiv⟩ := cutoff_fderiv_bound
  let e : Space := Pi.single i 1
  let g : Space → ℝ := fun x => ‖partialTest i f x‖ + (C * ‖e‖) * ‖f x‖
  have hg : MemLp g 2 volume :=
    (((partialTest i f).memLp 2 volume).norm).add ((f.memLp 2 volume).norm.const_mul _)
  apply tendsto_scalar_toLp_of_domination _ _ g hg
  · intro n x
    change ‖fderiv ℝ (cutoff n • (f : Space → ℂ)) x e - fderiv ℝ (f : Space → ℂ) x e‖ ≤ ‖g x‖
    rw [fderiv_smul (((cutoff_smooth n).differentiable (by simp)).differentiableAt) f.differentiableAt]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply]
    have hsub : cutoff n x • fderiv ℝ (f : Space → ℂ) x e -
        fderiv ℝ (f : Space → ℂ) x e = (cutoff n x - 1) • fderiv ℝ (f : Space → ℂ) x e := by
      rw [sub_smul, one_smul]
    rw [add_sub_right_comm, hsub]
    have hprod : ‖(cutoff n x - 1) • fderiv ℝ (f : Space → ℂ) x e‖ ≤ ‖partialTest i f x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_abs_sub_one n x)
    have hcross : ‖fderiv ℝ (cutoff n) x e • f x‖ ≤ (C * ‖e‖) * ‖f x‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hderiv n x) (norm_nonneg _)))
        (norm_nonneg _)
    have hgpos : 0 ≤ g x := by dsimp [g]; positivity
    exact (norm_add_le _ _).trans (by rw [Real.norm_of_nonneg hgpos]; exact add_le_add hprod hcross)
  · intro x
    filter_upwards [eventually_cutoff_locally_one x] with n h
    have heq : (cutoff n • (f : Space → ℂ)) =ᶠ[𝓝 x] (f : Space → ℂ) := by
      filter_upwards [h] with y hy
      change cutoff n y = 1 at hy
      change cutoff n y • f y = f y
      rw [hy, one_smul]
    exact congrArg (fun d : Space →L[ℝ] ℂ => d e) (heq.fderiv_eq (𝕜 := ℝ))

/-- Every Schwartz test field is the graph-norm limit of compactly
supported smooth test fields. -/
theorem schwartzCurlGraph_approximated_by_compact (φ : Fin 3 → Test) :
    ∃ χ : ℕ → Fin 3 → Test, (∀ n i, HasCompactSupport (χ n i : Space → ℂ)) ∧
      Tendsto (fun n => schwartzCurlGraph (χ n)) atTop (𝓝 (schwartzCurlGraph φ)) := by
  let χ : ℕ → Fin 3 → Test := fun n i => cutoffTest n (φ i)
  refine ⟨χ, fun n i => cutoffTest_support n (φ i), tendsto_subtype_rng.mpr ?_⟩
  have hv : Tendsto (fun n => testField (χ n)) atTop (𝓝 (testField φ)) :=
    (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr (fun i => cutoffTest_tendsto (φ i)))
  have hc : Tendsto (fun n => testCurl (χ n)) atTop (𝓝 (testCurl φ)) :=
    (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr (fun i =>
        (partial_cutoffTest_tendsto (i + 1) (φ (i + 2))).sub
          (partial_cutoffTest_tendsto (i + 2) (φ (i + 1)))))
  exact (WithLp.prod_continuous_toLp 2 Field Field).continuousAt.tendsto.comp (hv.prodMk_nhds hc)

/-- Compactly supported smooth vector tests are dense in the full weak-curl graph. -/
theorem dense_compact_schwartzCurlGraph :
    Dense (schwartzCurlGraph '' {φ : Fin 3 → Test | ∀ i, HasCompactSupport (φ i : Space → ℂ)}) := by
  apply dense_iff_closure_eq.mpr
  apply Set.eq_univ_of_forall
  intro u
  refine denseRange_schwartzCurlGraph.induction_on u isClosed_closure ?_
  intro φ
  obtain ⟨χ, hχ, hlim⟩ := schwartzCurlGraph_approximated_by_compact φ
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨χ n, hχ n, rfl⟩)

/-- A first-order estimate on pairs of compactly supported smooth fields
implies bounded invertibility on the full magnetic operator graph. -/
theorem realResolvent_of_compact_pair_estimate (ε : Space →ᵇ ℝ) {m : ℝ} (hm : 0 < m)
    (hε : ∀ x, m ≤ ε x) (z K : ℝ) (hK : 0 ≤ K)
    (ht : ∀ φ ψ : Fin 3 → Test, (∀ i, HasCompactSupport (φ i : Space → ℂ)) →
      (∀ i, HasCompactSupport (ψ i : Space → ℂ)) → ‖testField φ‖ ≤ K *
      (‖testCurl φ - fieldMultiplier ε (testField ψ)‖ +
        ‖testCurl ψ - (z : ℂ) • testField φ‖)) : RealResolvent ε z := by
  apply realResolvent_of_schwartz_pair_estimate ε hm hε z K hK
  intro φ ψ
  obtain ⟨χ, hχ, hχlim⟩ := schwartzCurlGraph_approximated_by_compact φ
  obtain ⟨η, hη, hηlim⟩ := schwartzCurlGraph_approximated_by_compact ψ
  have hχv := hcurlField.continuous.continuousAt.tendsto.comp hχlim
  have hχc := hcurlCurl.continuous.continuousAt.tendsto.comp hχlim
  have hηv := hcurlField.continuous.continuousAt.tendsto.comp hηlim
  have hηc := hcurlCurl.continuous.continuousAt.tendsto.comp hηlim
  exact le_of_tendsto_of_tendsto hχv.norm (tendsto_const_nhds.mul
    ((hχc.sub ((fieldMultiplier ε).continuous.continuousAt.tendsto.comp hηv)).norm.add
      (hηc.sub (tendsto_const_nhds.smul hχv)).norm))
    (Eventually.of_forall fun n => ht (χ n) (η n) (hχ n) (hη n))

end Maxwell
