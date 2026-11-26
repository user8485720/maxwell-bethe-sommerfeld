import Maxwell.Multiplier
import Mathlib.MeasureTheory.Function.UnifTight

/-! # Strong convergence of reciprocal multiplication

A measurable uniformly positive coefficient induces a bounded multiplier on
vector-valued `L²`. Convergence in measure of the coefficients implies strong
operator convergence, using the integrable envelope of each fixed `L²` test.
-/

noncomputable section
namespace Maxwell

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]

section Multipliers

variable [NormedSpace ℂ E]

private theorem reciprocal_norm_bound {a m : ℝ} (hm : 0 < m) (ha : m ≤ a) :
    ‖((a : ℂ))⁻¹‖ ≤ m⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hm.trans_le ha)]
  exact inv_anti₀ hm ha

private theorem memLp_reciprocal_smul (a : X → ℝ) (ha : AEMeasurable a μ) {m : ℝ}
    (hm : 0 < m) (hlo : ∀ᵐ x ∂μ, m ≤ a x) (u : Lp E 2 μ) :
    MemLp (fun x => ((a x : ℂ))⁻¹ • u x) 2 μ := by
  apply (Lp.memLp u).of_le_mul (c := m⁻¹)
  · exact ((Complex.continuous_ofReal.measurable.comp_aemeasurable ha).inv.aestronglyMeasurable).smul
      (Lp.aestronglyMeasurable u)
  · filter_upwards [hlo] with x hx
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (reciprocal_norm_bound hm hx) (norm_nonneg _))

private def reciprocalL2Linear (a : X → ℝ) (ha : AEMeasurable a μ) {m : ℝ}
    (hm : 0 < m) (hlo : ∀ᵐ x ∂μ, m ≤ a x) : Lp E 2 μ →ₗ[ℂ] Lp E 2 μ where
  toFun u := (memLp_reciprocal_smul a ha hm hlo u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add u v, (memLp_reciprocal_smul a ha hm hlo (u + v)).coeFn_toLp,
      (memLp_reciprocal_smul a ha hm hlo u).coeFn_toLp, (memLp_reciprocal_smul a ha hm hlo v).coeFn_toLp,
      Lp.coeFn_add ((memLp_reciprocal_smul a ha hm hlo u).toLp _)
        ((memLp_reciprocal_smul a ha hm hlo v).toLp _)] with x huv hsum hu hv h_add
    simp only [hsum, h_add, huv, Pi.add_apply, hu, hv, smul_add]
  map_smul' z u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul z u, (memLp_reciprocal_smul a ha hm hlo (z • u)).coeFn_toLp,
      (memLp_reciprocal_smul a ha hm hlo u).coeFn_toLp,
      Lp.coeFn_smul z ((memLp_reciprocal_smul a ha hm hlo u).toLp _)] with x hzu hprod hu h_smul
    simp only [RingHom.id_apply, hprod, h_smul, hzu, Pi.smul_apply, hu]
    exact smul_comm _ _ _

/-- Reciprocal multiplication by a measurable uniformly positive coefficient
on complex vector-valued L² over any measure space. -/
def l2ReciprocalMultiplier (a : X → ℝ) (ha : AEMeasurable a μ) {m : ℝ}
    (hm : 0 < m) (hlo : ∀ᵐ x ∂μ, m ≤ a x) : Lp E 2 μ →L[ℂ] Lp E 2 μ :=
  (reciprocalL2Linear a ha hm hlo).mkContinuous m⁻¹ (fun u => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hlo, (memLp_reciprocal_smul a ha hm hlo u).coeFn_toLp] with x hx hu
    change ‖(memLp_reciprocal_smul a ha hm hlo u).toLp _ x‖ ≤ m⁻¹ * ‖u x‖
    rw [hu]
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (reciprocal_norm_bound hm hx) (norm_nonneg _)))

theorem l2ReciprocalMultiplier_ae (a : X → ℝ) (ha : AEMeasurable a μ) {m : ℝ}
    (hm : 0 < m) (hlo : ∀ᵐ x ∂μ, m ≤ a x) (u : Lp E 2 μ) :
    ∀ᵐ x ∂μ, l2ReciprocalMultiplier a ha hm hlo u x = ((a x : ℂ))⁻¹ • u x :=
  (memLp_reciprocal_smul a ha hm hlo u).coeFn_toLp

theorem l2ReciprocalMultiplier_norm_le (a : X → ℝ) (ha : AEMeasurable a μ) {m : ℝ}
    (hm : 0 < m) (hlo : ∀ᵐ x ∂μ, m ≤ a x) :
    ‖l2ReciprocalMultiplier (E := E) a ha hm hlo‖ ≤ m⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hm.le) _

omit [NormedSpace ℂ E] in
private theorem eLpNorm_indicator_le_of_ae_norm_le {f : X → E} {g : X → ℝ}
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) (s : Set X) :
    eLpNorm (s.indicator f) 2 μ ≤ eLpNorm (s.indicator g) 2 μ := by
  apply eLpNorm_mono_ae
  filter_upwards [h] with x hx
  by_cases hs : x ∈ s
  · simpa only [indicator_of_mem hs] using hx
  · simp only [indicator_of_notMem hs, norm_zero, le_refl]

/-- For each fixed L² field, convergence in measure of the coefficients and
a common positive lower bound suffice for strong convergence of the
reciprocal products. The L² field supplies the envelope on any measure space. -/
theorem tendsto_l2ReciprocalMultiplier_of_tendstoInMeasure
    {a : ℕ → X → ℝ} {b : X → ℝ} {m : ℝ} (hm : 0 < m)
    (ha : ∀ n, AEMeasurable (a n) μ) (hb : AEMeasurable b μ)
    (hl : ∀ n, ∀ᵐ x ∂μ, m ≤ a n x) (hbl : ∀ᵐ x ∂μ, m ≤ b x)
    (hconv : TendstoInMeasure μ a atTop b) (u : Lp E 2 μ) :
    Tendsto (fun n => l2ReciprocalMultiplier (a n) (ha n) hm (hl n) u) atTop
      (𝓝 (l2ReciprocalMultiplier b hb hm hbl u)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n x => ((a n x : ℂ))⁻¹ • u x) (fun n => memLp_reciprocal_smul (a n) (ha n) hm (hl n) u)
    (fun x => ((b x : ℂ))⁻¹ • u x) (memLp_reciprocal_smul b hb hm hbl u)).2
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, _, hms⟩ := (hconv.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  let g (x : X) : ℝ := m⁻¹ * ‖u x‖
  have hg : MemLp g 2 μ := (Lp.memLp u).norm.const_mul _
  let f (n : ℕ) (x : X) : E := ((a (ns (ms n)) x : ℂ))⁻¹ • u x
  have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖f n x‖ ≤ ‖g x‖ := by
    filter_upwards [hl (ns (ms n))] with x hx
    have hn : 0 ≤ g x := mul_nonneg (inv_nonneg.mpr hm.le) (norm_nonneg _)
    rw [Real.norm_of_nonneg hn]
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (reciprocal_norm_bound hm hx) (norm_nonneg _))
  have hui : UnifIntegrable f 2 μ := by
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := hg.eLpNorm_indicator_le (by norm_num) (by simp) hε
    exact ⟨δ, hδ, fun n s hs hμs =>
      (eLpNorm_indicator_le_of_ae_norm_le (hdom n) s).trans (hδ' s hs hμs)⟩
  have hut : UnifTight f 2 μ := by
    intro ε hε
    obtain ⟨s, hs, hs'⟩ := (unifTight_const (ι := ℕ) (by simp) hg) hε
    exact ⟨s, hs, fun n => (eLpNorm_indicator_le_of_ae_norm_le (hdom n) sᶜ).trans (hs' n)⟩
  refine tendsto_Lp_of_tendsto_ae (by norm_num) (by simp)
    (fun n => (memLp_reciprocal_smul _ (ha (ns (ms n))) hm (hl (ns (ms n))) u).1)
    (memLp_reciprocal_smul b hb hm hbl u) hui hut ?_
  filter_upwards [hms, hbl] with x hx hbx
  change Tendsto (fun n => a (ns (ms n)) x) atTop (𝓝 (b x)) at hx
  exact (((Complex.continuous_ofReal.tendsto _).comp hx).inv₀
    (Complex.ofReal_ne_zero.mpr (hm.trans_le hbx).ne')).smul tendsto_const_nhds

/-- An `L¹` approximation of a uniformly elliptic coefficient converges
strongly after reciprocal multiplication on each fixed `L²` field. -/
theorem tendsto_l2ReciprocalMultiplier_of_l1
    {a : ℕ → X → ℝ} {b : X → ℝ} {m : ℝ} (hm : 0 < m)
    (ha : ∀ n, AEMeasurable (a n) μ) (hb : AEMeasurable b μ)
    (hl : ∀ n, ∀ᵐ x ∂μ, m ≤ a n x) (hbl : ∀ᵐ x ∂μ, m ≤ b x)
    (hconv : Tendsto (fun n => eLpNorm (a n - b) 1 μ) atTop (𝓝 0)) (u : Lp E 2 μ) :
    Tendsto (fun n => l2ReciprocalMultiplier (a n) (ha n) hm (hl n) u) atTop
      (𝓝 (l2ReciprocalMultiplier b hb hm hbl u)) :=
  tendsto_l2ReciprocalMultiplier_of_tendstoInMeasure hm ha hb hl hbl
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun n => (ha n).aestronglyMeasurable)
      hb.aestronglyMeasurable hconv) u

end Multipliers

/-- Real reciprocal multiplication is symmetric on complex Hilbert-space-valued L². -/
theorem l2ReciprocalMultiplier_symmetric [InnerProductSpace ℂ E]
    (a : X → ℝ) (ha : AEMeasurable a μ) {m : ℝ}
    (hm : 0 < m) (hlo : ∀ᵐ x ∂μ, m ≤ a x) :
    ((l2ReciprocalMultiplier (E := E) a ha hm hlo : Lp E 2 μ →L[ℂ] Lp E 2 μ) :
      Lp E 2 μ →ₗ[ℂ] Lp E 2 μ).IsSymmetric := by
  intro u v
  change inner ℂ (l2ReciprocalMultiplier a ha hm hlo u) v =
    inner ℂ u (l2ReciprocalMultiplier a ha hm hlo v)
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [l2ReciprocalMultiplier_ae a ha hm hlo u, l2ReciprocalMultiplier_ae a ha hm hlo v]
    with x hu hv
  rw [hu, hv, inner_smul_left, inner_smul_right, ← Complex.ofReal_inv]
  rw [show starRingEnd ℂ (((a x)⁻¹ : ℝ) : ℂ) = (((a x)⁻¹ : ℝ) : ℂ) from Complex.conj_ofReal _]

/-- The material upper bound gives the reciprocal L² form bound. -/
theorem l2ReciprocalMultiplier_quadratic_lower [InnerProductSpace ℂ E]
    (a : X → ℝ) (ha : AEMeasurable a μ) {m M : ℝ} (hm : 0 < m)
    (hlo : ∀ᵐ x ∂μ, m ≤ a x) (hhi : ∀ᵐ x ∂μ, a x ≤ M) (u : Lp E 2 μ) :
    M⁻¹ * ‖u‖ ^ 2 ≤ (inner ℂ u (l2ReciprocalMultiplier a ha hm hlo u)).re := by
  let v := l2ReciprocalMultiplier a ha hm hlo u
  have hu : (inner ℂ u u).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [← hu]
  change M⁻¹ * (inner ℂ u u).re ≤ (inner ℂ u v).re
  rw [L2.inner_def, L2.inner_def]
  change M⁻¹ * RCLike.re (∫ x, inner ℂ (u x) (u x) ∂μ) ≤
    RCLike.re (∫ x, inner ℂ (u x) (v x) ∂μ)
  have h1 := L2.integrable_inner (𝕜 := ℂ) u u
  have h2 := L2.integrable_inner (𝕜 := ℂ) u v
  rw [← integral_re h1, ← integral_re h2, ← integral_const_mul]
  apply integral_mono_ae (h1.re.const_mul _) h2.re
  filter_upwards [hlo, hhi, l2ReciprocalMultiplier_ae a ha hm hlo u] with x hlo' hhi' hv
  change M⁻¹ * (inner ℂ (u x) (u x)).re ≤ (inner ℂ (u x) (v x)).re
  rw [show v x = _ from hv, inner_smul_right, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (hm.trans_le hlo') hhi')
    (inner_self_nonneg (𝕜 := ℂ))

end Maxwell
