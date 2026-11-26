import MaxwellND.Coercive
import MaxwellND.Resolvent

/-! # An a priori estimate characterizes the real Maxwell resolvent

Uniform exclusion estimates on closed magnetic two-forms in the operator domain suffice.
Surjectivity is obtained from positivity of the inverse at minus one and
closed, dense range of a bounded self-adjoint operator.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000
namespace MaxwellND
variable {n : ℕ}
open MeasureTheory
open scoped BoundedContinuousFunction

private theorem isUnit_of_selfAdjoint_lower_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →L[ℂ] E) (hsa : IsSelfAdjoint A)
    (K : NNReal) (hK : ∀ x, ‖x‖ ≤ (K : ℝ) * ‖A x‖) : IsUnit A := by
  have hanti := A.antilipschitz_of_bound (K := K) hK
  rw [ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz]
  refine ⟨?_, ⟨K, hanti⟩⟩
  rw [Submodule.topologicalClosure_eq_top_iff, A.orthogonal_range,
    (ContinuousLinearMap.isSelfAdjoint_iff'.mp hsa), LinearMap.ker_eq_bot]
  exact hanti.injective

/-- On a positive uniformly elliptic scalar dielectric, a lower bound for
`Mε - z` on its full domain implies that z belongs to the genuine resolvent. -/
theorem realResolvent_of_apriori (ε : Space n →ᵇ ℝ) {m : ℝ} (hm : 0 < m)
    (hε : ∀ x, m ≤ ε x) (z K : ℝ) (hK : 0 ≤ K)
    (hest : ∀ u f, ShiftedGraph ε z u f → ‖u‖ ≤ K * ‖f‖) : RealResolvent ε z := by
  obtain ⟨R, hpos, hR⟩ := exists_positive_resolvent_neg_one ε hm hε
  let c : ℂ := ((z - (-1) : ℝ) : ℂ)
  let A : ClosedTwoForm n →L[ℂ] ClosedTwoForm n := 1 - c • R
  have hc : IsSelfAdjoint c := by simp [IsSelfAdjoint, c]
  have hsa : IsSelfAdjoint A := (IsSelfAdjoint.one _).sub (hc.smul hpos.isSelfAdjoint)
  let B : NNReal := ⟨1 + ‖c‖ * K, by positivity⟩
  apply (realResolvent_iff_unit_shift ε (-1) z R hR).2
  apply isUnit_of_selfAdjoint_lower_bound A hsa B
  intro y
  have he : A y + c • R y = y := sub_add_cancel _ _
  have hg : ShiftedGraph ε z (R y) (A y) := by
    rw [shiftedGraph_move ε (-1) z, hR]
    change R (A y + c • R y) = R y
    rw [he]
  have hu := hest _ _ hg
  calc
    ‖y‖ = ‖A y + c • R y‖ := congrArg norm he.symm
    _ ≤ ‖A y‖ + ‖c • R y‖ := norm_add_le _ _
    _ ≤ (B : ℝ) * ‖A y‖ := by
      rw [norm_smul]
      change _ ≤ (1 + ‖c‖ * K) * ‖A y‖
      nlinarith [mul_le_mul_of_nonneg_left hu (norm_nonneg c)]

/-- Absence of approximate eigenfields is equivalent to resolvent membership
without any separate source-solvability hypothesis. -/
theorem realResolvent_iff_apriori (ε : Space n →ᵇ ℝ) {m : ℝ} (hm : 0 < m)
    (hε : ∀ x, m ≤ ε x) (z : ℝ) :
    RealResolvent ε z ↔ ∃ K : ℝ, 0 ≤ K ∧
      ∀ u f, ShiftedGraph ε z u f → ‖u‖ ≤ K * ‖f‖ := by
  constructor
  · intro h
    exact ((realResolvent_iff_solve_estimate ε z).mp h).2
  · rintro ⟨K, hK, he⟩
    exact realResolvent_of_apriori ε hm hε z K hK he


/-- Weyl's criterion on the actual Maxwell graph: every positive residual
tolerance at a spectral energy is attained by a normalized field. -/
theorem realSpectrum_iff_approximate_modes (ε : Space n →ᵇ ℝ) {m : ℝ} (hm : 0 < m)
    (hε : ∀ x, m ≤ ε x) (z : ℝ) :
    z ∈ RealSpectrum ε ↔ ∀ η : ℝ, 0 < η → ∃ u f : ClosedTwoForm n,
      ShiftedGraph ε z u f ∧ ‖u‖ = 1 ∧ ‖f‖ < η := by
  change (¬ RealResolvent ε z) ↔ _
  rw [realResolvent_iff_apriori ε hm hε z]
  constructor
  · intro h η hη
    have hn : ¬ ∀ u f, ShiftedGraph ε z u f → ‖u‖ ≤ η⁻¹ * ‖f‖ :=
      fun he => h ⟨η⁻¹, (inv_pos.mpr hη).le, he⟩
    push_neg at hn
    obtain ⟨u, f, hgf, hb⟩ := hn
    have hu : 0 < ‖u‖ := (mul_nonneg (inv_pos.mpr hη).le (norm_nonneg _)).trans_lt hb
    let s : ℂ := ((‖u‖⁻¹ : ℝ) : ℂ)
    have hs : ‖s‖ = ‖u‖⁻¹ := by
      simp [s, Complex.norm_real]
    refine ⟨s • u, s • f, hgf.smul s, ?_, ?_⟩
    · rw [norm_smul, hs, inv_mul_cancel₀ hu.ne']
    · rw [norm_smul, hs, inv_mul_lt_iff₀ hu]
      rw [inv_mul_lt_iff₀ hη] at hb
      simpa [mul_comm] using hb
  · intro h ⟨K, hK, he⟩
    have hp : 0 < K + 1 := by linarith
    obtain ⟨u, f, hgf, hnorm, hsmall⟩ := h (K + 1)⁻¹ (inv_pos.mpr hp)
    have hb := he u f hgf
    rw [hnorm] at hb
    have hmul : (K+1) * ‖f‖ < 1 := by
      exact (mul_lt_mul_of_pos_left hsmall hp).trans_eq (mul_inv_cancel₀ hp.ne')
    nlinarith [norm_nonneg f]


/-- A full first-order pair estimate on the two weak exterior graphs implies
the true independent-source resolvent property. Only the two-form trial
needs to be alternating. The estimate may allow arbitrary divergence. -/
theorem realResolvent_of_weak_pair_estimate (ε : Space n →ᵇ ℝ) {m : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) (z K : ℝ) (hK : 0 ≤ K)
    (hest : ∀ (B F : TwoForm n) (C E : OneForm n), (∀ i j, B (i,j) = -B (j,i)) →
      WeakCodifferential B C → WeakExterior E F →
      ‖B‖ ≤ K * (‖C - fieldMultiplier ε E‖ + ‖F - (z : ℂ) • B‖)) :
    RealResolvent ε z := by
  apply realResolvent_of_apriori ε hm hε z K hK
  intro u f h
  obtain ⟨c, q, hc, hq, hf⟩ := h
  have hmul : fieldMultiplier ε q = c := by
    apply PiLp.ext
    intro i
    apply Lp.ext
    filter_upwards [fieldMultiplier_ae ε q i, hq i] with x hx he
    have hn : (ε x : ℂ) ≠ 0 := by exact_mod_cast (hm.trans_le (hε x)).ne'
    rw [hx, he, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have hAlt : ∀ i j, u.val (i,j) = -u.val (j,i) :=
    ((mem_closedTwoFormSpace_iff _).1 u.property).1
  have he := hest _ _ _ _ hAlt hc hf
  change ‖u.val‖ ≤ K * (‖c - fieldMultiplier ε q‖ +
    ‖((f + (z : ℂ) • u : ClosedTwoForm n) : TwoForm n) - (z : ℂ) • u.val‖) at he
  simpa only [hmul, sub_self, norm_zero, Submodule.coe_add, Submodule.coe_smul_of_tower,
    add_sub_cancel_right, zero_add, Submodule.norm_coe] using he

end MaxwellND
