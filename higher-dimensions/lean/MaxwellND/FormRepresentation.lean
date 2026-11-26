import MaxwellND.Coercive

/-! Variational characterization of the whole-space magnetic graph. -/

noncomputable section

namespace MaxwellND

open scoped BoundedContinuousFunction InnerProductSpace

variable {n : ℕ}

/-- The closed magnetic quadratic form has domain consisting of closed
two-forms with an \(L^2\) weak codifferential. This is its operator graph
tested against the entire form domain. The factor two compensates for
the ordered-pair magnetic inner product. -/
def MagneticFormGraph (ε : Space n → ℝ) (u f : ClosedTwoForm n) : Prop :=
  ∃ c q : OneForm n, WeakCodifferential u.val c ∧ InversePermittivity ε c q ∧
    ∀ (v : ClosedTwoForm n) (d : OneForm n), WeakCodifferential v.val d →
      inner ℂ v f = 2 * inner ℂ d q

theorem MagneticGraph.formGraph {ε : Space n → ℝ} {u f : ClosedTwoForm n}
    (h : MagneticGraph ε u f) : MagneticFormGraph ε u f := by
  obtain ⟨c, q, hc, hq, hf⟩ := h
  exact ⟨c, q, hc, hq, fun v d hd =>
    weakExterior_green hf hd ((mem_closedTwoFormSpace_iff _).1 v.property).1⟩

private theorem form_test_eq_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) (a : ℂ) (ha : 0 ≤ a.re)
    (he : -inner ℂ v v = 2 * a) : v = 0 := by
  have hr := congrArg Complex.re he
  have hn : (inner ℂ v v).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [Complex.neg_re, hn] at hr
  norm_num [Complex.mul_re] at hr
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖v‖]))

theorem magneticGraph_iff_formGraph_of_multiplier {ε : Space n → ℝ}
    (T : OneForm n →L[ℂ] OneForm n)
    (hT : ∀ c q, InversePermittivity ε c q ↔ q = T c)
    (hpos : ∀ c, 0 ≤ (inner ℂ c (T c)).re) (hR : RealResolvent ε (-1))
    (u f : ClosedTwoForm n) : MagneticGraph ε u f ↔ MagneticFormGraph ε u f := by
  refine ⟨MagneticGraph.formGraph, ?_⟩
  rintro ⟨c, q, hc, hq, he⟩
  obtain rfl := (hT c q).1 hq
  obtain ⟨R, hR⟩ := hR
  let w := R (f + u)
  let g := f + (u - w)
  have hw : ShiftedGraph ε (-1) w (f + u) := (hR _ _).2 rfl
  have hg : MagneticGraph ε w g := by
    simpa only [ShiftedGraph, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul,
      sub_eq_add_neg, add_assoc, g] using hw
  obtain ⟨e, r, hc', hr, he'⟩ := hg.formGraph
  obtain rfl := (hT e r).1 hr
  let v := u - w
  have hδ : WeakCodifferential v.val (c - e) := by
    simpa only [v, sub_eq_add_neg, Submodule.coe_add, Submodule.coe_neg, neg_one_smul]
      using hc.add (hc'.smul (-1))
  have h₁ := he v (c - e) hδ
  have h₂ := he' v (c - e) hδ
  have hinner : -inner ℂ v v = 2 * inner ℂ (c - e) (T (c - e)) := by
    have hv : inner ℂ v g = inner ℂ v f + inner ℂ v v := by
      change inner ℂ v (f + v) = _
      exact inner_add_right _ _ _
    rw [hv] at h₂
    rw [map_sub T c e, inner_sub_right (c - e) (T c) (T e)]
    linear_combination h₁ - h₂
  have hzero : v = 0 := form_test_eq_self _ _ (hpos _) hinner
  have huw : u = w := sub_eq_zero.mp hzero
  have hgf : g = f := by
    change f + v = f
    rw [hzero, add_zero]
  simpa only [← huw, hgf] using hg

/-- For bounded continuous uniformly positive permittivity the weak graph is
exactly the operator associated with the conventional closed magnetic form. -/
theorem magneticGraph_iff_formGraph (ε : Space n →ᵇ ℝ) {m : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) (u f : ClosedTwoForm n) :
    MagneticGraph ε u f ↔ MagneticFormGraph ε u f := by
  let a := reciprocalCoefficient ε hm hε
  let T := fieldMultiplier a
  have ha (x : Space n) : 0 ≤ a x := inv_nonneg.mpr (hm.le.trans (hε x))
  have hpos (c : OneForm n) : 0 ≤ (inner ℂ c (T c)).re := by
    change 0 ≤ RCLike.re (inner ℂ c (T c))
    rw [inner_re_symm (𝕜 := ℂ)]
    exact (fieldMultiplier_isPositive a ha).2 c
  exact magneticGraph_iff_formGraph_of_multiplier T
    (inversePermittivity_iff_reciprocal ε hm hε) hpos
    (realResolvent_neg_one_of_uniform_lower_bound ε hm hε) u f

end MaxwellND
