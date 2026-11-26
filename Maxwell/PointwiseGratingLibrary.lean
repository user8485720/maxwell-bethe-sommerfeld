import Maxwell.PointwiseGrating
import Maxwell.HillLibrary

/-! # Finite libraries of nearby smooth profiles

A compact set of coupling and energy parameters with nonzero coupling admits a
single finite library of smooth perturbations of any prescribed smooth periodic
profile, with a common positive discriminant margin.
-/

noncomputable section

namespace Maxwell.Hill

open scoped ContDiff

/-- A smooth perturbation within a uniform tolerance, periodic over finitely
many cells of the base potential. -/
structure NearbySmoothProfile (W : ℝ → ℝ) (T ε : ℝ) where
  potential : ℝ → ℝ
  cellCount : ℕ
  cellCount_pos : 0 < cellCount
  smooth : ContDiff ℝ ∞ potential
  periodic : Function.Periodic potential ((cellCount : ℝ) * T)
  close : ∀ x, |potential x - W x| ≤ ε / 2

/-- The positive superperiod of a nearby smooth profile. -/
theorem NearbySmoothProfile.period_pos {W : ℝ → ℝ} {T ε : ℝ}
    (hT : 0 < T) (V : NearbySmoothProfile W T ε) : 0 < (V.cellCount : ℝ) * T :=
  mul_pos (by exact_mod_cast V.cellCount_pos) hT

/-- A compact set of physical parameters with nonzero coupling can be covered
by finitely many smooth perturbations of the same base profile, with a uniform
positive hyperbolicity margin. Each perturbation may use its own integer
multiple of the base period. -/
theorem exists_finite_close_hyperbolic_library {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (W : ℝ → ℝ) (hW : ContDiff ℝ ∞ W) (hp : Function.Periodic W T)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hc : ∀ p ∈ K, p.1 ≠ 0) :
    ∃ (F : Finset (NearbySmoothProfile W T ε)) (η : ℝ), 0 < η ∧
      ∀ p ∈ K, ∃ V ∈ F, 2 + η ≤
        |couplingDiscriminant V.potential V.smooth.continuous (V.period_pos hT) V.periodic p| := by
  apply exists_finite_hyperbolic_library (fun V : NearbySmoothProfile W T ε => V.potential)
    (fun V => (V.cellCount : ℝ) * T) (fun V => V.smooth.continuous)
    (fun V => V.period_pos hT) (fun V => V.periodic) hK
  intro p hpk
  obtain ⟨n, hn, V, hV, hpV, hclose, hgap⟩ :=
    exists_close_hyperbolic_potential hT (hc p hpk) hε W hW hp (E := p.2)
  exact ⟨⟨V, n, hn, hV, hpV, hclose⟩, hgap⟩

end Maxwell.Hill
