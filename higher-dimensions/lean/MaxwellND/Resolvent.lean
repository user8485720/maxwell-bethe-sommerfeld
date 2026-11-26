import MaxwellND.Operator
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Openness of the true Maxwell resolvent on the energy axis

The proof factors the shifted distributional graph through the inverse at a
known resolvent energy. Its domain never has to be extended to the whole space.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
namespace MaxwellND
variable {n : ℕ}
open Set Topology

/-- Moving the spectral parameter only translates the right-hand side. -/
theorem shiftedGraph_move (ε : Space n → ℝ) (z w : ℝ) (u f : ClosedTwoForm n) :
    ShiftedGraph ε w u f ↔ ShiftedGraph ε z u (f + ((w - z : ℝ) : ℂ) • u) := by
  unfold ShiftedGraph
  rw [add_assoc, ← add_smul]
  simp

private theorem moved_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (R : E →L[ℂ] E) (c : ℂ) (hc : IsUnit (1 - c • R)) :
    ∃ T : E →L[ℂ] E, ∀ u f : E, R f + c • R u = u ↔ T f = u := by
  obtain ⟨V, hV⟩ := hc
  refine ⟨(↑(V⁻¹) : E →L[ℂ] E) * R, ?_⟩
  intro u f
  have hleft : (↑V : E →L[ℂ] E) u = u - c • R u := by rw [hV]; rfl
  have hchange : R f + c • R u = u ↔ R f = (↑V : E →L[ℂ] E) u := by
    rw [hleft, eq_sub_iff_add_eq]
  rw [hchange]
  constructor
  · intro h
    change (↑(V⁻¹) : E →L[ℂ] E) (R f) = u
    rw [h]
    change ((↑(V⁻¹) : E →L[ℂ] E) * ↑V) u = u
    simp
  · intro h
    calc
      R f = ((↑V : E →L[ℂ] E) * ↑(V⁻¹)) (R f) := by simp
      _ = (↑V : E →L[ℂ] E) u := congrArg (↑V : E →L[ℂ] E) h

/-- Factor every shift through one genuine inverse at a fixed real energy.
The bounded factor acts on the entire Hilbert space. -/
theorem realResolvent_iff_unit_shift (ε : Space n → ℝ) (z w : ℝ)
    (R : ClosedTwoForm n →L[ℂ] ClosedTwoForm n)
    (hR : ∀ u f, ShiftedGraph ε z u f ↔ R f = u) :
    RealResolvent ε w ↔ IsUnit (1 - ((w - z : ℝ) : ℂ) • R) := by
  let c : ℂ := ((w - z : ℝ) : ℂ)
  let A : ClosedTwoForm n →L[ℂ] ClosedTwoForm n := 1 - c • R
  have move (u f : ClosedTwoForm n) : ShiftedGraph ε w u f ↔ R (f + c • u) = u :=
    (shiftedGraph_move ε z w u f).trans (hR _ _)
  have hgraph (f : ClosedTwoForm n) : ShiftedGraph ε w (R f) (A f) := by
    apply (move _ _).2
    change R ((f - c • R f) + c • R f) = R f
    rw [sub_add_cancel]
  constructor
  · rintro ⟨S, hS⟩
    apply ContinuousLinearMap.isUnit_iff_bijective.mpr
    change Function.Bijective A
    constructor
    · intro f g he
      have hRf : S (A f) = R f := (hS _ _).1 (hgraph f)
      have hRg : S (A g) = R g := (hS _ _).1 (hgraph g)
      have hfg := hRf.symm.trans ((congrArg S he).trans hRg)
      change f - c • R f = g - c • R g at he
      rw [hfg] at he
      exact sub_left_inj.mp he
    · intro f
      have h := (move _ _).1 ((hS (S f) f).2 rfl)
      refine ⟨f + c • S f, ?_⟩
      change f + c • S f - c • R (f + c • S f) = f
      rw [h, add_sub_cancel_right]
  · intro hu
    obtain ⟨T,hT⟩ := moved_inverse R c hu
    refine ⟨T, fun u f => ?_⟩
    rw [move, map_add, map_smul]
    exact hT u f

/-- A small-norm bounded perturbation of a resolvent energy is still in the resolvent. -/
theorem realResolvent_of_small_shift (ε : Space n → ℝ) (z w : ℝ)
    (R : ClosedTwoForm n →L[ℂ] ClosedTwoForm n)
    (hR : ∀ u f, ShiftedGraph ε z u f ↔ R f = u)
    (hnorm : ‖((w - z : ℝ) : ℂ) • R‖ < 1) :
    RealResolvent ε w :=
  (realResolvent_iff_unit_shift ε z w R hR).2 (isUnit_one_sub_of_norm_lt_one hnorm)

theorem isOpen_realResolvent (ε : Space n → ℝ) : IsOpen {z | RealResolvent ε z} := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨R, hR⟩
  have hc : Continuous (fun w : ℝ => ‖((w-z : ℝ) : ℂ) • R‖) := by fun_prop
  have hopen := isOpen_lt hc (continuous_const (y := (1:ℝ)))
  have hmem : z ∈ {w : ℝ | ‖((w-z : ℝ) : ℂ) • R‖ < 1} := by
    change ‖((z-z : ℝ) : ℂ) • R‖ < 1
    have hz : ((z-z : ℝ) : ℂ) = 0 := by simp
    simpa only [hz, norm_smul, norm_zero, zero_mul] using (zero_lt_one : (0:ℝ) < 1)
  exact Filter.mem_of_superset (hopen.mem_nhds hmem) fun w hw =>
    realResolvent_of_small_shift ε z w R hR hw

theorem isClosed_realSpectrum (ε : Space n → ℝ) : IsClosed (RealSpectrum ε) :=
  (isOpen_realResolvent ε).isClosed_compl

private theorem inverse_scalar_shift_unit {A : Type*} [Ring A] [Algebra ℝ A]
    (s : ℝ) (hs : s ≠ 0) (r : A) :
    IsUnit (1 - s⁻¹ • r) ↔ IsUnit (algebraMap ℝ A s - r) := by
  have he : algebraMap ℝ A s * (1 - s⁻¹ • r) = algebraMap ℝ A s - r := by
    rw [← Algebra.smul_def, smul_sub, smul_smul, mul_inv_cancel₀ hs, one_smul,
      Algebra.algebraMap_eq_smul_one]
  have hu := (isUnit_iff_ne_zero.mpr hs).map (algebraMap ℝ A)
  have hc : Commute (algebraMap ℝ A s) (1 - s⁻¹ • r) := Algebra.commutes _ _
  rw [← he, Commute.isUnit_mul_iff hc]
  exact (and_iff_right hu).symm

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
/-- The reciprocal spectral transform between a bounded inverse and the
unbounded magnetic operator. This uses the real scalar spectrum of a bounded
operator on the complex field space. -/
theorem realSpectrum_shift_reciprocal (ε : Space n → ℝ) (z s : ℝ) (hs : s ≠ 0)
    (R : ClosedTwoForm n →L[ℂ] ClosedTwoForm n)
    (hR : ∀ u f, ShiftedGraph ε z u f ↔ R f = u) :
    z + s⁻¹ ∈ RealSpectrum ε ↔ s ∈ spectrum ℝ R := by
  change (¬ RealResolvent ε (z + s⁻¹)) ↔ _
  rw [realResolvent_iff_unit_shift ε z _ R hR, spectrum.mem_iff, add_sub_cancel_left]
  apply not_congr
  have hcast : (((s⁻¹ : ℝ) : ℂ) • R) = (s⁻¹ : ℝ) • R :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) (s⁻¹) R).symm
  rw [hcast]
  exact inverse_scalar_shift_unit s hs R

/-- The inverse of a single-valued magnetic graph is injective. -/
theorem magnetic_inverse_injective (ε : Space n → ℝ) (z : ℝ)
    (R : ClosedTwoForm n →L[ℂ] ClosedTwoForm n)
    (hR : ∀ u f, ShiftedGraph ε z u f ↔ R f = u) : Function.Injective R := by
  intro f g h
  have hf := (hR (R f) f).2 rfl
  have hg := (hR (R f) g).2 h.symm
  exact add_right_cancel (MagneticGraph.unique hf hg)


/-- Joint gap retention for any parameterized family of materials whose inverse
at one common energy is norm-continuous. -/
theorem isClosed_spectral_graph_of_continuous_inverse {X : Type*} [TopologicalSpace X]
    (a : X → Space n → ℝ) (z : ℝ) (R : X → ClosedTwoForm n →L[ℂ] ClosedTwoForm n)
    (hR : ∀ x u f, ShiftedGraph (a x) z u f ↔ R x f = u) (hc : Continuous R) :
    IsClosed {p : X × ℝ | p.2 ∈ RealSpectrum (a p.1)} := by
  let F (p : X × ℝ) : ClosedTwoForm n →L[ℂ] ClosedTwoForm n :=
    1 - ((p.2 - z : ℝ) : ℂ) • R p.1
  have hF : Continuous F := continuous_const.sub
    ((Complex.continuous_ofReal.comp (continuous_snd.sub continuous_const)).smul
      (hc.comp continuous_fst))
  have hset : {p : X × ℝ | p.2 ∈ RealSpectrum (a p.1)} = (F ⁻¹' {T | IsUnit T})ᶜ := by
    ext p
    exact not_congr (realResolvent_iff_unit_shift (a p.1) z p.2 (R p.1) (hR p.1))
  rw [hset]
  exact (Units.isOpen.preimage hF).isClosed_compl

end MaxwellND
