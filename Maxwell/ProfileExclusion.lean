import Maxwell.ProfileTensor
import Maxwell.MaxwellRegularity
import Maxwell.SmoothFourierSeries
import Maxwell.Scalarization

/-! # Hill admission for weak Maxwell modes and scalar realization -/
noncomputable section
namespace Maxwell.Separation.Smooth
open scoped BoundedContinuousFunction ContDiff

/-- Every nonzero weak physical Maxwell mode of the profile tensor forces a joint
Hill tuple at the same energy and quasimomentum, including the pole cases. -/
theorem hill_admission_of_profile_cellMode {P r z : ℝ} (hP : 0 < P) (k : X) (hz : 0 < z)
    (hr : r ≤ 1/100) (p : ℝ →ᵇ ℝ) (hs : ContDiff ℝ ∞ (p : ℝ → ℝ))
    (hp : Function.Periodic (p : ℝ → ℝ) P) (hb : ∀ s, |p s| ≤ r)
    (hn : ¬ Fiber.NoCellMode (2*Real.pi/P) k
      (Fiber.diagonalMaterial hP.ne' (profileTensor p) (profileTensor_periodic p hp)) (z : ℂ)) :
    ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ SeparatedHillAdmission hP k principalAxes t z
      (fun _ s => z * p s) (fun _ => continuous_const.mul p.continuous)
      (fun _ s => congrArg (z * ·) (hp s)) := by
  classical
  simp only [Fiber.NoCellMode, not_forall] at hn
  obtain ⟨H,E,hH,hE,hn⟩ := hn
  have hEn : E ≠ 0 := by
    intro h
    subst E
    have hzH : (z : ℂ) • H = 0 := by
      apply lp.ext
      funext n
      have he := hE n
      change Fiber.curlL _ 0 = ((z : ℂ) • H) n at he
      simpa only [map_zero] using he.symm
    have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
    exact hn ⟨(smul_eq_zero.mp hzH).resolve_left hzC, rfl⟩
  have hl (i : Axis) (x : X) : 1/2 ≤ profileTensor p i x := by
    have h := (abs_le.mp (profileTensor_contrast p hb i x)).1
    linarith
  obtain ⟨U,hU,hc,hcoef⟩ := Fiber.exists_smooth_periodic_cellCoefficients hP.ne' E
    (fun n j => (Fiber.cellSobolev_of_smooth_diagonal_mode hP k (profileTensor p)
      (profileTensor_periodic p hp) (profileTensor_smooth p hs) (by norm_num : (0 : ℝ) < 1/2)
      hl hz hH hE n).2.coordinate_moment j)
  apply profileTensor_admission_of_representative hP k hz hr p hs hp hb hU hc
  · rwa [hcoef]
  · rw [hcoef]
    exact Fiber.mem_cellElectricEigenspace_iff.mpr ⟨H,hH,hE⟩

/-- Excluding separated one-dimensional Hill data over a compact energy set
produces a smooth unit-periodic scalar dielectric with the rescaled energies in
the resolvent of the whole-space solenoidal magnetic Maxwell operator. -/
theorem exists_unit_scalar_seed_of_profile_hill_exclusion {v α : ℝ} {P : ℕ} (hP : 0 < P)
    (hv : 0 < v) (hv' : v ≤ 1/100) (hα : 32 * Real.sqrt v < α)
    (p : ℝ →ᵇ ℝ) (hs : ContDiff ℝ ∞ (p : ℝ → ℝ))
    (hp : Function.Periodic (p : ℝ → ℝ) (P : ℝ)) (hb : ∀ s, |p s| ≤ v)
    {Z : Set ℝ} (hZ : IsCompact Z) (hpos : ∀ z ∈ Z, 0 < z)
    (hex : ∀ k ∈ Bloch.momentumBox P, ∀ z ∈ Z, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ¬ SeparatedHillAdmission (by exact_mod_cast hP : (0 : ℝ) < P) k principalAxes t z
        (fun _ s => z * p s) (fun _ => continuous_const.mul p.continuous)
        (fun _ s => congrArg (z * ·) (hp s))) :
    ∃ ε : X →ᵇ ℝ, IsDielectric ε α ∧ ContDiff ℝ ∞ (ε : X → ℝ) ∧
      ∀ z ∈ Z, RealResolvent ε ((P : ℝ)^2*z) := by
  have hT : 0 < (P : ℝ) := by exact_mod_cast hP
  apply ScalarTransfer.exists_unit_scalar_seed_of_diagonal_exclusion hP hv hv' hα
    (profileTensor p) (profileTensor_smooth p hs) (profileTensor_contrast p hb)
    (profileTensor_periodic p hp) hZ hpos
  intro k hk z hz
  by_contra hn
  obtain ⟨t,ht₁,ht₂,had⟩ := hill_admission_of_profile_cellMode hT k (hpos z hz) hv' p hs hp hb hn
  exact hex k hk z hz t ⟨ht₁,ht₂⟩ had

end Maxwell.Separation.Smooth
