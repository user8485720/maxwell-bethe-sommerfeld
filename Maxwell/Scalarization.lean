import Maxwell.HomogenizedLimit
import Maxwell.FiberExclusion
import Maxwell.DiagonalMaterial
import Maxwell.NativeSeed
import Maxwell.ScalarPlaneData

/-! # Scalar realization of a weak diagonal Maxwell gap -/
noncomputable section
namespace Maxwell.ScalarTransfer
open Set Filter
open scoped Topology BoundedContinuousFunction ContDiff

/-- One finite oscillation scale suffices for a whole compact set of positive
energies excluded by a weak, smooth diagonal tensor. The scalar coefficient is
given explicitly at each scale. -/
theorem scalarMaterial_eventually_noCellMode {v : ℝ} {P : ℕ} (hP : 0 < P)
    (hv : 0 < v) (hv' : v ≤ 1/100) (b : Fin 3 → Space →ᵇ ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (b i : Space → ℝ)) (hb : ∀ i x, |b i x - 1| ≤ 3*v)
    (hp : ∀ i, Bloch.Periodic (P : ℝ) (fun x => (b i x : ℂ)))
    {Z : Set ℝ} (hZ : IsCompact Z) (hpos : ∀ z ∈ Z, 0 < z)
    (hex : ∀ k ∈ Bloch.momentumBox P, ∀ z ∈ Z,
      Fiber.NoCellMode (2 * Real.pi / P) k
        (Fiber.diagonalMaterial (Nat.cast_ne_zero.mpr hP.ne') b hp) (z : ℂ)) :
    ∀ᶠ n : ℕ in atTop, ∀ k ∈ Bloch.momentumBox P, ∀ z ∈ Z,
      Fiber.NoCellMode (2 * Real.pi / P) k (Fiber.cellMaterial (Nat.cast_ne_zero.mpr hP.ne')
        (scalarMaterial hv hv' b hs hb n) (scalarMaterial_periodic hv hv' b hs hb hp n)) (z : ℂ) := by
  have hT : 0 < (P : ℝ) := by exact_mod_cast hP
  let ε := scalarMaterial hv hv' b hs hb
  have hper (n : ℕ) := scalarMaterial_periodic hv hv' b hs hb hp n
  let A := Fiber.diagonalMaterial hT.ne' b hp
  let Aₙ (n : ℕ) := Fiber.cellMaterial hT.ne' (ε n) (hper n)
  have hact (n : Fiber.Lattice) (i : Fiber.Axis) :
      A (lp.single 2 n (Fiber.axisPolarization i)) =
        Fiber.planeDiagonalCoefficients hT.ne' b hp n (Fiber.axisPolarization i) := by
    rw [← Fiber.cellCoefficients_planeVector hT.ne' n (Fiber.axisPolarization i)]
    exact Fiber.diagonalMaterial_cellVector hT.ne' b hp (Fiber.planeVector_periodic hT.ne' n _)
      (fun j => (Fiber.planeVector_contDiff _ _ _ j (r := 0)).continuous)
  have hl (n : ℕ) (x : Space) : 1/8 ≤ ε n x := (scalarMaterial_bounds hv hv' b hs hb n x).1.1
  have hh (n : ℕ) (x : Space) : ε n x ≤ 4 := (scalarMaterial_bounds hv hv' b hs hb n x).1.2
  have hnorm (n : ℕ) (x : Space) : ‖ε n x‖ ≤ 4 := by
    rw [Real.norm_of_nonneg (by linarith [hl n x])]
    exact hh n x
  have hA (n : ℕ) : ‖Aₙ n‖ ≤ 4 :=
    (Fiber.norm_cellMaterial_le hT.ne' _ _).trans (BoundedContinuousFunction.norm_le_of_nonempty.mpr (hnorm n))
  have hg := Fiber.eventually_noCellMode_of_correctors (by positivity : 0 < 2 * Real.pi / (P : ℝ))
    Aₙ A (by norm_num : (0 : ℝ) < 1/8) hA (fun n => Fiber.cellMaterial_coercive hT.ne' _ _ (hl n))
    (fun n => Fiber.cellMaterial_isSelfAdjoint hT.ne' (ε n) (hper n))
    (Fiber.diagonalMaterial_isSelfAdjoint hT.ne' b hp) (Bloch.isCompact_momentumBox P) hZ hpos
    (fun k _ => Fiber.hasCellCorrectors_of_planeCorrectors hT k ε hper b hp A hact hnorm
      (scalarMaterial_plane_data hP hv hv' b hs hb hp)) hex
  exact hg

/-- The compact energy set is in the whole-space resolvent for one common
choice of microfrequency and every larger choice. -/
theorem scalarMaterial_eventually_realResolvent {v : ℝ} {P : ℕ} (hP : 0 < P)
    (hv : 0 < v) (hv' : v ≤ 1/100) (b : Fin 3 → Space →ᵇ ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (b i : Space → ℝ)) (hb : ∀ i x, |b i x - 1| ≤ 3*v)
    (hp : ∀ i, Bloch.Periodic (P : ℝ) (fun x => (b i x : ℂ)))
    {Z : Set ℝ} (hZ : IsCompact Z) (hpos : ∀ z ∈ Z, 0 < z)
    (hex : ∀ k ∈ Bloch.momentumBox P, ∀ z ∈ Z,
      Fiber.NoCellMode (2 * Real.pi / P) k
        (Fiber.diagonalMaterial (Nat.cast_ne_zero.mpr hP.ne') b hp) (z : ℂ)) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ Z, RealResolvent (scalarMaterial hv hv' b hs hb n) z := by
  have hT : 0 < (P : ℝ) := by exact_mod_cast hP
  have hg := scalarMaterial_eventually_noCellMode hP hv hv' b hs hb hp hZ hpos hex
  filter_upwards [hg] with n hn z hz
  exact Maxwell.realResolvent_of_noCellMode hT (scalarMaterial hv hv' b hs hb n)
    (by norm_num : (0 : ℝ) < 1/8) (fun x => (scalarMaterial_bounds hv hv' b hs hb n x).1.1)
    (scalarMaterial_periodic hv hv' b hs hb hp n) (hpos z hz).ne' (fun k hk => hn k hk z hz)

/-- A diagonal cell exclusion window gives one smooth unit-periodic scalar
dielectric within the requested contrast, with all rescaled energies excluded. -/
theorem exists_unit_scalar_seed_of_diagonal_exclusion {v α : ℝ} {P : ℕ} (hP : 0 < P)
    (hv : 0 < v) (hv' : v ≤ 1/100) (hα : 32 * Real.sqrt v < α) (b : Fin 3 → Space →ᵇ ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (b i : Space → ℝ)) (hb : ∀ i x, |b i x - 1| ≤ 3*v)
    (hp : ∀ i, Bloch.Periodic (P : ℝ) (fun x => (b i x : ℂ)))
    {Z : Set ℝ} (hZ : IsCompact Z) (hpos : ∀ z ∈ Z, 0 < z)
    (hex : ∀ k ∈ Bloch.momentumBox P, ∀ z ∈ Z,
      Fiber.NoCellMode (2 * Real.pi / P) k
        (Fiber.diagonalMaterial (Nat.cast_ne_zero.mpr hP.ne') b hp) (z : ℂ)) :
    ∃ ε : Space →ᵇ ℝ, IsDielectric ε α ∧ ContDiff ℝ ∞ (ε : Space → ℝ) ∧
      ∀ z ∈ Z, RealResolvent ε ((P : ℝ)^2 * z) := by
  obtain ⟨n, hn⟩ := (scalarMaterial_eventually_realResolvent hP hv hv' b hs hb hp hZ hpos hex).exists
  let ε := scalarMaterial hv hv' b hs hb n
  exact ⟨integerRescale P ε, smooth_unit_seed_of_native_exclusion hP ε
    (scalarMaterial_periodic hv hv' b hs hb hp n)
    (fun x => (by norm_num : (0 : ℝ) < 1/8).trans_le (scalarMaterial_bounds hv hv' b hs hb n x).1.1)
    (scalarMaterial_smooth hv hv' b hs hb n) hα (fun x => (scalarMaterial_bounds hv hv' b hs hb n x).2.le) hn⟩

end Maxwell.ScalarTransfer
