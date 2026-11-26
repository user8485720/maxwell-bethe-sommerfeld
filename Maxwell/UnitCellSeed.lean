import Maxwell.PeriodFolding
import Maxwell.ProfileExclusion

/-! # Unit-cell seed exclusion from native-period cell data -/

noncomputable section
namespace Maxwell.Fiber

open MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- A material of integer native period P has unit period after compression by P. -/
theorem periodic_unit_of_integerRescale_native {P : ℕ} (s : Bloch.Space →ᵇ ℝ)
    (hp : Bloch.Periodic (P : ℝ) (fun x => (s x : ℂ))) :
    Bloch.Periodic 1 (fun x => (integerRescale P s x : ℂ)) := by
  intro n x
  change (s ((P : ℝ) • (x + Bloch.latticeVector 1 n)) : ℂ) = (s ((P : ℝ) • x) : ℂ)
  have h : (P : ℝ) • (x + Bloch.latticeVector 1 n) =
      (P : ℝ) • x + Bloch.latticeVector P n := by
    funext i
    simp [Bloch.latticeVector, mul_add]
  rw [h]
  exact hp n ((P : ℝ) • x)

private theorem cellProjection_native_rescale {P : ℕ} (hP : 0 < P) (x : Bloch.Space) :
    cellProjection (P : ℝ) ((P : ℝ) • x) = cellProjection 1 x := by
  have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  funext i
  simp only [cellProjection, Pi.smul_apply, smul_eq_mul, div_one]
  rw [mul_div_cancel_left₀ _ hP']

/-- The native and unit fractional-coordinate tori have the same multiplier. -/
theorem cellMaterial_integerRescale_native {P : ℕ} (hP : 0 < P) (s : Bloch.Space →ᵇ ℝ)
    (hp : Bloch.Periodic (P : ℝ) (fun x => (s x : ℂ)))
    (hp₁ : Bloch.Periodic 1 (fun x => (integerRescale P s x : ℂ))) :
    cellMaterial one_ne_zero (integerRescale P s) hp₁ =
      cellMaterial (Nat.cast_ne_zero.mpr hP.ne') s hp := by
  have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  ext u : 1
  apply cellFourier.injective
  apply Lp.ext
  filter_upwards [cellMaterial_ae one_ne_zero (integerRescale P s) hp₁ u,
    cellMaterial_ae hP' s hp u] with q h₁ hT
  rw [h₁, hT]
  obtain ⟨x, rfl⟩ := cellProjection_surjective (T := 1) one_ne_zero q
  have hq : materialOnTorus hP' s hp (cellProjection 1 x) = (s ((P : ℝ) • x) : ℂ) := by
    rw [← cellProjection_native_rescale hP, materialOnTorus_projection]
  rw [hq, materialOnTorus_projection]
  rfl

private theorem curl_scale_wave (t a : ℝ) (k : Wave) (n : Lattice) (u : Polarization) :
    curl (wave (t * a) (t • k) n) u = (t : ℂ) • curl (wave a k n) u := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [curl, wave, PiLp.smul_apply] <;> ring

private theorem cellCurl_native {P : ℕ} {k : Wave} {u c : CellL2}
    (h : CellCurl (2 * Real.pi) k u c) :
    CellCurl (2 * Real.pi / (P : ℝ)) ((P : ℝ)⁻¹ • k) u ((P : ℂ)⁻¹ • c) := by
  intro n
  rw [show 2 * Real.pi / (P : ℝ) = (P : ℝ)⁻¹ * (2 * Real.pi) by rw [div_eq_inv_mul]]
  rw [curl_scale_wave, Complex.ofReal_inv, Complex.ofReal_natCast, h n]
  rfl

private theorem nativeMomentum_mem {P : ℕ} (hP : 0 < P) {k : Wave}
    (hk : k ∈ Bloch.momentumBox 1) : (P : ℝ)⁻¹ • k ∈ Bloch.momentumBox P := by
  have hP' : 0 < (P : ℝ) := by exact_mod_cast hP
  refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hP'.le) (hk.1 i), fun i => ?_⟩
  change (P : ℝ)⁻¹ * k i ≤ 2 * Real.pi / (P : ℝ)
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using hk.2 i) (inv_nonneg.mpr hP'.le)

/-- Native-cell kernel exclusion transfers to the compressed unit cell, with
energy multiplied by P² and the wavevector multiplied by P. -/
theorem noCellMode_integerRescale_native {P : ℕ} (hP : 0 < P) (s : Bloch.Space →ᵇ ℝ)
    (hp : Bloch.Periodic (P : ℝ) (fun x => (s x : ℂ)))
    (hp₁ : Bloch.Periodic 1 (fun x => (integerRescale P s x : ℂ)))
    {z : ℂ} (hn : ∀ k ∈ Bloch.momentumBox P,
      NoCellMode (2 * Real.pi / (P : ℝ)) k
        (cellMaterial (Nat.cast_ne_zero.mpr hP.ne') s hp) z) {k : Wave}
    (hk : k ∈ Bloch.momentumBox 1) :
    NoCellMode (2 * Real.pi) k (cellMaterial one_ne_zero (integerRescale P s) hp₁)
      ((P : ℂ)^2 * z) := by
  intro H E hH hE
  let A := cellMaterial (Nat.cast_ne_zero.mpr hP.ne') s hp
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  rw [cellMaterial_integerRescale_native hP s hp hp₁] at hH
  have hH' : CellCurl (2 * Real.pi / (P : ℝ)) ((P : ℝ)⁻¹ • k)
      H (A ((P : ℂ)⁻¹ • E)) := by
    rw [map_smul]
    exact cellCurl_native (P := P) hH
  have hE' := (cellCurl_native (P := P) hE).smul ((P : ℂ)⁻¹)
  have hz : (P : ℂ)⁻¹ * ((P : ℂ)⁻¹ * ((P : ℂ)^2 * z)) = z := by
    field_simp
  simp only [smul_smul, hz] at hE'
  obtain ⟨h₁, h₂⟩ := hn _ (nativeMomentum_mem hP hk) _ _ hH' hE'
  exact ⟨h₁, (smul_eq_zero.mp h₂).resolve_left (inv_ne_zero hP')⟩

end Maxwell.Fiber

namespace Maxwell.ScalarTransfer

open Set
open scoped BoundedContinuousFunction ContDiff

/-- Diagonal-cell exclusion yields a smooth scalar seed with native
exclusion carried directly to its rescaled unit-cell spectrum. -/
theorem exists_unit_scalar_seed_with_cell_exclusion_of_diagonal_exclusion
    {v α : ℝ} {P : ℕ} (hP : 0 < P)
    (hv : 0 < v) (hv' : v ≤ 1/100) (hα : 32 * Real.sqrt v < α)
    (b : Fin 3 → Space →ᵇ ℝ) (hs : ∀ i, ContDiff ℝ ∞ (b i : Space → ℝ))
    (hb : ∀ i x, |b i x - 1| ≤ 3*v)
    (hp : ∀ i, Bloch.Periodic (P : ℝ) (fun x => (b i x : ℂ)))
    {Z : Set ℝ} (hZ : IsCompact Z) (hpos : ∀ z ∈ Z, 0 < z)
    (hex : ∀ k ∈ Bloch.momentumBox P, ∀ z ∈ Z,
      Fiber.NoCellMode (2 * Real.pi / P) k
        (Fiber.diagonalMaterial (Nat.cast_ne_zero.mpr hP.ne') b hp) (z : ℂ)) :
    ∃ ε : Space →ᵇ ℝ, ∃ hpε : Bloch.Periodic 1 (fun x => (ε x : ℂ)),
      IsDielectric ε α ∧ ContDiff ℝ ∞ (ε : Space → ℝ) ∧
      (∀ x, ε x ∈ Icc (1/8 : ℝ) 4) ∧
      ∀ k ∈ Bloch.momentumBox 1, ∀ z ∈ Z,
        Fiber.NoCellMode (2 * Real.pi) k (Fiber.cellMaterial one_ne_zero ε hpε)
          (((P : ℝ)^2 * z : ℝ) : ℂ) := by
  obtain ⟨n, hn⟩ := (scalarMaterial_eventually_noCellMode hP hv hv' b hs hb hp hZ hpos hex).exists
  let s := scalarMaterial hv hv' b hs hb n
  let hper := scalarMaterial_periodic hv hv' b hs hb hp n
  let hper₁ := Fiber.periodic_unit_of_integerRescale_native s hper
  have hs₁ : ∀ x : Space, integerRescale P s x ∈ Icc (1/8 : ℝ) 4 :=
    fun x => (scalarMaterial_bounds hv hv' b hs hb n ((P : ℝ) • x)).1
  have hd := smooth_unit_seed_of_native_exclusion (Z := (∅ : Set ℝ)) hP s hper
    (fun x => (by norm_num : (0 : ℝ) < 1/8).trans_le (scalarMaterial_bounds hv hv' b hs hb n x).1.1)
    (scalarMaterial_smooth hv hv' b hs hb n) hα (fun x => (scalarMaterial_bounds hv hv' b hs hb n x).2.le)
    (fun z hz => False.elim hz)
  refine ⟨integerRescale P s, hper₁, hd.1, hd.2.1, hs₁, fun k hk z hz => ?_⟩
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast] using
    Fiber.noCellMode_integerRescale_native hP s hper hper₁ (fun l hl => hn l hl z hz) hk

end Maxwell.ScalarTransfer

namespace Maxwell.Separation.Smooth

open Set
open scoped BoundedContinuousFunction ContDiff

/-- Excluding all separated Hill admissions over a compact window gives a
smooth scalar seed with exclusion at every unit-cell quasimomentum. -/
theorem exists_unit_scalar_seed_with_cell_exclusion_of_profile_hill_exclusion
    {v α : ℝ} {P : ℕ} (hP : 0 < P) (hv : 0 < v) (hv' : v ≤ 1/100)
    (hα : 32 * Real.sqrt v < α) (p : ℝ →ᵇ ℝ) (hs : ContDiff ℝ ∞ (p : ℝ → ℝ))
    (hp : Function.Periodic (p : ℝ → ℝ) (P : ℝ)) (hb : ∀ s, |p s| ≤ v)
    {Z : Set ℝ} (hZ : IsCompact Z) (hpos : ∀ z ∈ Z, 0 < z)
    (hex : ∀ k ∈ Bloch.momentumBox P, ∀ z ∈ Z, ∀ t ∈ Icc (-1 : ℝ) 1,
      ¬ SeparatedHillAdmission (by exact_mod_cast hP : (0 : ℝ) < P) k principalAxes t z
        (fun _ s => z * p s) (fun _ => continuous_const.mul p.continuous)
        (fun _ s => congrArg (z * ·) (hp s))) :
    ∃ ε : X →ᵇ ℝ, ∃ hpε : Bloch.Periodic 1 (fun x => (ε x : ℂ)),
      IsDielectric ε α ∧ ContDiff ℝ ∞ (ε : X → ℝ) ∧
      (∀ x, ε x ∈ Icc (1/8 : ℝ) 4) ∧
      ∀ k ∈ Bloch.momentumBox 1, ∀ z ∈ Z,
        Fiber.NoCellMode (2 * Real.pi) k (Fiber.cellMaterial one_ne_zero ε hpε)
          (((P : ℝ)^2 * z : ℝ) : ℂ) := by
  have hT : 0 < (P : ℝ) := by exact_mod_cast hP
  apply ScalarTransfer.exists_unit_scalar_seed_with_cell_exclusion_of_diagonal_exclusion
    hP hv hv' hα (profileTensor p) (profileTensor_smooth p hs)
    (profileTensor_contrast p hb) (profileTensor_periodic p hp) hZ hpos
  intro k hk z hz
  by_contra hn
  obtain ⟨t, ht₁, ht₂, had⟩ := hill_admission_of_profile_cellMode hT k (hpos z hz) hv' p hs hp hb hn
  exact hex k hk z hz t ⟨ht₁, ht₂⟩ had

end Maxwell.Separation.Smooth
