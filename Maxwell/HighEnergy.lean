import Maxwell.Accumulation
import Maxwell.Resolvent
import Maxwell.UnboundedCurl
import Maxwell.Coercive

/-! # Unbounded physical spectrum from the solenoidal curl

If a bounded resolvent were itself invertible, every solenoidal field
would have a square-integrable curl. The closed graph theorem would then
bound curl in the field norm. An unbounded family of transverse fields
rules this out. The continuous functional calculus converts the resulting
noninvertibility into positive spectral points of arbitrarily large energy.
-/

noncomputable section
namespace Maxwell
open scoped BoundedContinuousFunction

/-- A resolvent of the closed curl--curl graph cannot be invertible as a
bounded endomorphism when curl has unbounded norm on solenoidal fields. -/
theorem not_isUnit_magnetic_inverse (ε : Space → ℝ) (z : ℝ) (R : Solenoidal →L[ℂ] Solenoidal)
    (hR : ∀ u f, ShiftedGraph ε z u f ↔ R f = u) : ¬ IsUnit R := by
  intro hunit
  have hall (u : Solenoidal) : ∃ c, WeakCurl u.val c := by
    obtain ⟨f, hf⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).surjective u
    obtain ⟨c, q, hc, hq, he⟩ := (hR _ _).2 hf
    exact ⟨c, hc⟩
  choose deriv hderiv using hall
  let D : Solenoidal →ₗ[ℂ] Field := {
    toFun := deriv
    map_add' := fun u v => (hderiv (u+v)).unique ((hderiv u).add (hderiv v))
    map_smul' := fun a u => (hderiv (a • u)).unique ((hderiv u).smul a) }
  have hclosed : IsClosed (D.graph : Set (Solenoidal × Field)) := by
    have hset : (D.graph : Set (Solenoidal × Field)) =
        (fun p : Solenoidal × Field => (p.1.val, p.2)) ⁻¹'
          {p : Field × Field | WeakCurl p.1 p.2} := by
      ext p
      change p.2 = deriv p.1 ↔ WeakCurl p.1.val p.2
      exact ⟨fun e => e.symm ▸ hderiv p.1, fun h => h.unique (hderiv p.1)⟩
    rw [hset]
    exact isClosed_weakCurl.preimage ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)
  let T : Solenoidal →L[ℂ] Field := ContinuousLinearMap.ofIsClosedGraph hclosed
  obtain ⟨u, c, hc, hu, hlarge⟩ := weakCurl_unbounded ‖T‖
  let v : Solenoidal := ⟨u, hu⟩
  have he : T v = c := (hderiv v).unique hc
  exact hlarge.not_ge (he ▸ T.le_opNorm v)

/-- Spectral unboundedness is a consequence of the geometry of curl and
positivity of the inverse at energy minus one. -/
theorem realSpectrum_unbounded_of_positive_inverse
    (ε : Space → ℝ) (R : Solenoidal →L[ℂ] Solenoidal) (hpos : R.IsPositive)
    (hR : ∀ u f, ShiftedGraph ε (-1) u f ↔ R f = u) : ¬ BddAbove (RealSpectrum ε) := by
  apply not_bddAbove_iff.mpr
  intro b
  let d := |b| + 2
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨s, hs, hpos', hsmall⟩ := exists_pos_lt_mem_spectrum_of_injective_of_not_isUnit R hpos
    (magnetic_inverse_injective ε (-1) R hR) (not_isUnit_magnetic_inverse ε (-1) R hR)
    d⁻¹ (inv_pos.mpr hd)
  refine ⟨-1 + s⁻¹, (realSpectrum_shift_reciprocal ε (-1) s hpos'.ne' R hR).2 hs, ?_⟩
  have hds : d < s⁻¹ := by
    rwa [lt_inv_comm₀ hd hpos']
  dsimp [d] at hds
  linarith [le_abs_self b]

/-- The actual whole-space Maxwell spectrum is unbounded for every bounded
continuous dielectric with a uniform positive lower bound. -/
theorem realSpectrum_unbounded (ε : Space →ᵇ ℝ) {m : ℝ} (hm : 0 < m)
    (hε : ∀ x, m ≤ ε x) : ¬ BddAbove (RealSpectrum ε) := by
  obtain ⟨R, hpos, hR⟩ := exists_positive_resolvent_neg_one ε hm hε
  exact realSpectrum_unbounded_of_positive_inverse ε R hpos hR

end Maxwell
