import Maxwell.HillResonance
import Maxwell.HillGapOpening

/-! # Pointwise smooth gap opening with a superperiod

A continuous energy change reaches a nearby rational Floquet phase, where a real
mode repeats over an integer number of cells. Moving the potential by a constant
at nonzero coupling makes that mode solve the equation at the prescribed energy.
A further smooth periodic change then opens a gap at that energy.
-/

noncomputable section

namespace Maxwell.Hill

open scoped ContDiff

/-- At any nonzero coupling and real energy, an arbitrarily small smooth
perturbation with an integer superperiod gives a hyperbolic transfer. The
pointwise bound by half the tolerance also controls the global supremum. -/
theorem exists_close_hyperbolic_potential {T c E ε : ℝ}
    (hT : 0 < T) (hc : c ≠ 0) (hε : 0 < ε)
    (W : ℝ → ℝ) (hW : ContDiff ℝ ∞ W) (hp : Function.Periodic W T) :
    ∃ (n : ℕ) (hn : 0 < n) (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V)
      (hVp : Function.Periodic V ((n : ℝ) * T)),
      (∀ x, |V x - W x| ≤ ε / 2) ∧
      2 < |discriminant (q := fun x => c * V x - E)
        ((continuous_const.mul hV.continuous).sub continuous_const)
        (T := (n : ℝ) * T) (mul_pos (by exact_mod_cast hn) hT)
        (fun x => by simp only [hVp x])| := by
  let V₀ := fun x => c * W x
  have hV₀ : Continuous V₀ := continuous_const.mul hW.continuous
  have hp₀ : Function.Periodic V₀ T := fun x => by simp only [V₀, hp x]
  by_cases hb : |energyDiscriminant hV₀ hT hp₀ E| ≤ 2
  · have hca := abs_pos.mpr hc
    have htol : 0 < ε * |c| / 4 := by positivity
    obtain ⟨F, hF, n, hn, u, du, hnonzero, hup, hdup, hu, hdu⟩ :=
      exists_nearby_real_periodic_mode hV₀ hT hp₀ htol hb
    have hP : 0 < (n : ℝ) * T := mul_pos (by exact_mod_cast hn) hT
    let s := (E-F)/c
    let W₀ := fun x => W x + s
    have hW₀ : ContDiff ℝ ∞ W₀ := hW.add contDiff_const
    have hWp : Function.Periodic W ((n : ℝ) * T) := by
      simpa only [nsmul_eq_mul] using hp.nsmul n
    have hW₀p : Function.Periodic W₀ ((n : ℝ) * T) := fun x => by simp only [W₀, hWp x]
    have hshift (x : ℝ) : c * W₀ x - E = V₀ x - F := by
      dsimp [W₀, V₀, s]
      field_simp
      ring
    have hdu₀ (x : ℝ) : HasDerivAt du ((c * W₀ x - E) * u x) x := by
      rw [hshift]
      exact hdu x
    obtain ⟨V, hV, hVp, hclose, hgap⟩ :=
      exists_close_potential_of_periodic_mode hP hc (show 0 < ε/4 by positivity)
        W₀ hW₀ hW₀p u du hu hdu₀ hup hdup hnonzero
    have hs : |s| < ε / 4 := by
      dsimp [s]
      rw [abs_div, div_lt_iff₀ hca, abs_sub_comm]
      convert hF using 1
      ring
    refine ⟨n, hn, V, hV, hVp, ?_, (hgap.trans_le (le_abs_self _))⟩
    intro x
    have hx : |V x-W x| ≤ |V x-W₀ x| + |s| := by
      have heq : V x-W x = V x-W₀ x+s := by dsimp [W₀]; ring
      rw [heq]
      exact abs_add_le _ _
    linarith [hclose x]
  · have hgap : 2 < |energyDiscriminant hV₀ hT hp₀ E| := lt_of_not_ge hb
    have hperiod : (1 : ℝ) * T = T := one_mul T
    have hWp : Function.Periodic W ((1 : ℕ) * T) := by simpa using hp
    refine ⟨1, by decide, W, hW, hWp, ?_, ?_⟩
    · intro x
      simpa using (show 0 ≤ ε / 2 by positivity)
    · simp only [Nat.cast_one]
      simp only [hperiod]
      exact hgap

end Maxwell.Hill
