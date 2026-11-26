import Maxwell.Weyl

/-! # Schwartz test fields form a core for the full weak curl -/

noncomputable section
namespace Maxwell
open Set

def schwartzCurlGraph (φ : Fin 3 → Test) : HCurl := hcurlOfWeakCurl (weakCurl_testField φ)

set_option maxHeartbeats 1500000 in
/-- If a graph field is perpendicular to every Schwartz graph, then its
curl has weak curl equal to the negative of its original field. Green's
identity forces both components to vanish. -/
theorem schwartzCurlGraph_dense_span :
    (Submodule.span ℂ (range schwartzCurlGraph)).topologicalClosure = ⊤ := by
  apply (Submodule.topologicalClosure_eq_top_iff (K := Submodule.span ℂ (range schwartzCurlGraph))).mpr
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  have hweak : WeakCurl (hcurlCurl u) (-(hcurlField u)) := by
    rw [weakCurl_iff_test_identity]
    intro φ
    have e := hu (schwartzCurlGraph φ) (Submodule.subset_span (Set.mem_range_self φ))
    change inner ℂ (testField φ) (hcurlField u) + inner ℂ (testCurl φ) (hcurlCurl u) = 0 at e
    rw [inner_neg_right]
    exact neg_eq_iff_add_eq_zero.mpr (by simpa [add_comm] using e)
  have h := (weakCurl_hcurl u).green hweak
  rw [inner_neg_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  change ((‖hcurlCurl u‖ : ℝ) : ℂ)^2 = -((‖hcurlField u‖ : ℝ) : ℂ)^2 at h
  have hre : ‖hcurlCurl u‖^2 = -‖hcurlField u‖^2 := by exact_mod_cast h
  apply norm_eq_zero.mp
  have hn := hcurl_norm_sq u
  nlinarith [norm_nonneg u, sq_nonneg ‖hcurlField u‖, sq_nonneg ‖hcurlCurl u‖]


theorem hcurlField_injective : Function.Injective hcurlField := by
  intro u v h
  have hc : hcurlCurl u = hcurlCurl v := ((h ▸ weakCurl_hcurl u) : WeakCurl (hcurlField v) (hcurlCurl u)).unique (weakCurl_hcurl v)
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext h hc

def schwartzCurlLinear : (Fin 3 → Test) →ₗ[ℂ] HCurl where
  toFun := schwartzCurlGraph
  map_add' φ ψ := by
    apply hcurlField_injective
    rw [map_add]
    apply PiLp.ext
    intro i
    exact (SchwartzMap.toLpCLM ℂ ℂ 2 MeasureTheory.volume).map_add (φ i) (ψ i)
  map_smul' a φ := by
    apply hcurlField_injective
    rw [map_smul]
    apply PiLp.ext
    intro i
    exact (SchwartzMap.toLpCLM ℂ ℂ 2 MeasureTheory.volume).map_smul a (φ i)

theorem denseRange_schwartzCurlGraph : DenseRange schwartzCurlGraph := by
  change Dense (LinearMap.range schwartzCurlLinear : Set HCurl)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  have hs : Submodule.span ℂ (range schwartzCurlGraph) = LinearMap.range schwartzCurlLinear := by
    change Submodule.span ℂ (LinearMap.range schwartzCurlLinear : Set HCurl) = _
    exact Submodule.span_eq _
  rw [← hs]
  exact schwartzCurlGraph_dense_span


open scoped BoundedContinuousFunction

/-- A uniform first-order estimate on Schwartz pairs yields an inverse for
the full magnetic graph. The trial pairs can have arbitrary divergence. -/
theorem realResolvent_of_schwartz_pair_estimate (ε : Space →ᵇ ℝ) {m : ℝ} (hm : 0 < m)
    (hε : ∀ x, m ≤ ε x) (z K : ℝ) (hK : 0 ≤ K)
    (ht : ∀ φ ψ : Fin 3 → Test, ‖testField φ‖ ≤ K *
      (‖testCurl φ - fieldMultiplier ε (testField ψ)‖ +
        ‖testCurl ψ - (z : ℂ) • testField φ‖)) : RealResolvent ε z := by
  let P (v w : HCurl) : Prop := ‖hcurlField v‖ ≤ K *
    (‖hcurlCurl v - fieldMultiplier ε (hcurlField w)‖ +
      ‖hcurlCurl w - (z : ℂ) • hcurlField v‖)
  have hpc : IsClosed {q : HCurl × HCurl | P q.1 q.2} := by
    apply isClosed_le
    · exact (hcurlField.continuous.comp continuous_fst).norm
    · exact continuous_const.mul
        (((hcurlCurl.continuous.comp continuous_fst).sub ((fieldMultiplier ε).continuous.comp
          (hcurlField.continuous.comp continuous_snd))).norm.add
          ((hcurlCurl.continuous.comp continuous_snd).sub (continuous_const.smul
            (hcurlField.continuous.comp continuous_fst))).norm)
  have hall : ∀ v w, P v w := denseRange_schwartzCurlGraph.induction_on₂ hpc ht
  apply realResolvent_of_apriori ε hm hε z K hK
  intro u f h
  obtain ⟨c, q, hc, hq, hf⟩ := h
  have hmul : fieldMultiplier ε q = c := by
    apply PiLp.ext
    intro i
    apply MeasureTheory.Lp.ext
    filter_upwards [fieldMultiplier_ae ε q i, hq i] with x hx he
    have hn : (ε x : ℂ) ≠ 0 := by exact_mod_cast (hm.trans_le (hε x)).ne'
    rw [hx, he, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have he := hall (hcurlOfWeakCurl hc) (hcurlOfWeakCurl hf)
  change ‖u.val‖ ≤ K * (‖c - fieldMultiplier ε q‖ +
    ‖((f + (z : ℂ) • u : Solenoidal) : Field) - (z : ℂ) • u.val‖) at he
  simpa only [hmul, sub_self, norm_zero, Submodule.coe_add, Submodule.coe_smul_of_tower,
    add_sub_cancel_right, zero_add, Submodule.norm_coe] using he

end Maxwell
