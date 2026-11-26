import MaxwellND.BlochCompression
import MaxwellND.JointAdmission
import MaxwellND.HillSeed
import MaxwellND.ElectricDimension

/-! From the Hill grating gap to a smooth physical diagonal Bloch-cell exclusion. -/

noncomputable section
namespace MaxwellND.Smooth

open Maxwell Set
open scoped BoundedContinuousFunction ContDiff

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

variable {D : ℕ}

private theorem axialCharacter_eq_coordinate {P : ℝ} (hP : 0 < P)
    (θ : Vector (D + 1) ℝ) :
    axialCharacter θ = coordinateCharacter P (fun i => θ i / P) := by
  funext i
  rw [axialCharacter, coordinateCharacter_eq]
  rw [show P * (θ i / P) = θ i by field_simp]

private theorem scaledProfile_periodic {P z : ℝ} {W : ℝ →ᵇ ℝ}
    (hs : ContDiff ℝ ∞ (W : ℝ → ℝ)) (hp : Function.Periodic W P) (i : Fin (D + 1)) :
    scaledProfile z W hs i ∈ blochSpace P 1 := by
  intro j x
  change (z : ℂ) * (W ((x + P • dir j) i) : ℂ) =
    (1 : ℂ) * ((z : ℂ) * (W (x i) : ℂ))
  rw [one_mul]
  by_cases h : i = j
  · subst j
    have hcoord : (x + P • dir i) i = x i + P := by simp [dir]
    rw [hcoord, hp]
  · have hcoord : (x + P • dir j) i = x i := by simp [dir, Pi.single_eq_of_ne h]
    rw [hcoord]

private theorem diagonalRealBounds {z r : ℝ} (hz : 0 < z)
    (W : ℝ →ᵇ ℝ) (hb : ∀ x, |W x| ≤ r) (i : Fin (D + 1)) (x : X (D + 1)) :
    let H := ((D + 1 : ℕ) : ℝ) * (D : ℝ) * r
    z * (1 - H) ≤ z * (1 + ∑ j, (principalAxes i - principalAxes j) * W (x j)) ∧
      z * (1 + ∑ j, (principalAxes i - principalAxes j) * W (x j)) ≤ z * (1 + H) := by
  have hterm (j : Fin (D + 1)) :
      |(principalAxes i - principalAxes j) * W (x j)| ≤ (D : ℝ) * r := by
    have hdist : |principalAxes i - principalAxes j| ≤ (D : ℝ) :=
      axisValue_distance (axisValue_bounds i) j
    rw [abs_mul]
    exact mul_le_mul hdist (hb (x j)) (abs_nonneg _) (Nat.cast_nonneg D)
  have habs : |∑ j : Fin (D + 1), (principalAxes i - principalAxes j) * W (x j)| ≤
      ((D + 1 : ℕ) : ℝ) * (D : ℝ) * r := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
        using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (D+1)))) (fun j _ => hterm j))
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) hz.le,
    mul_le_mul_of_nonneg_left (by linarith) hz.le⟩

/-- The physical scalar total-energy space is finite dimensional by the Fourier cutoff. -/
theorem scaledScalarBlochEnergySpace_finite {P : ℝ} (hP : 0 < P)
    (θ : Vector (D + 1) ℝ) (z t : ℝ) (W : ℝ →ᵇ ℝ)
    (hs : ContDiff ℝ ∞ (W : ℝ → ℝ)) :
    FiniteDimensional ℝ
      (scalarBlochEnergySpace P θ (scaledProfile z W hs) principalAxes t z) := by
  let k : X (D + 1) := fun i => θ i / P
  have hchar : axialCharacter θ = coordinateCharacter P k := axialCharacter_eq_coordinate hP θ
  let V : Vector (D + 1) (A (D + 1)) := scaledProfile z W hs
  let S := scalarBlochEnergySpace P θ V principalAxes t z
  have hbound (i : Fin (D+1)) (x : X (D+1)) : ‖(V i).val x‖ ≤ |z| * ‖W‖ := by
    change ‖(z : ℂ) * (W (x i) : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm W (x i)) (abs_nonneg _)
  refine finiteDimensional_of_axial_equation hP k V principalAxes t z (fun _ => |z| * ‖W‖)
    hbound S ?_ ?_
  · rw [← hchar]
    exact inf_le_left
  · intro u hu
    simpa only [Algebra.smul_def] using (mem_axialEnergySpace.mp hu).2

/-- Any nonzero smooth physical diagonal cell solution gives exact Hill admission. -/
theorem hill_admitted_of_smooth_diagonal_mode {P : ℕ} (hP : 0 < P)
    (W : ℝ →ᵇ ℝ) (hs : ContDiff ℝ ∞ (W : ℝ → ℝ))
    (hp : Function.Periodic W (P : ℝ)) {r z : ℝ} (hz : 0 < z)
    (hr : 0 ≤ r) (hb : ∀ x, |W x| ≤ r)
    (hsmall : ((D + 1 : ℕ) : ℝ) * (D : ℝ) * r < 1)
    (θ : Vector (D + 1) ℝ)
    (F : Vector (D + 1) (A (D + 1))) (hF : F ≠ 0)
    (hphase : ∀ i, F i ∈ blochSpace (P : ℝ) (axialCharacter θ))
    (hEq : ∀ i x, (electricOperator (calculus (D + 1)) F i).val x =
      ((z * (1 + ∑ j, (principalAxes i - principalAxes j) * W (x j)) : ℝ) : ℂ) *
        (F i).val x) :
    HillAdmitted D P hP W hp z := by
  let V : Vector (D + 1) (A (D + 1)) := scaledProfile z W hs
  let C := potentialSum V
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hu : IsUnit (base z principalAxes V) := by
    apply scaledProfile_base_unit hz W hs hr hb
    simpa only [Nat.add_sub_cancel] using hsmall
  obtain ⟨B, hB⟩ := hu
  have hv (i : Fin (D + 1)) : V i ∈ blochSpace (P : ℝ) 1 :=
    scaledProfile_periodic hs hp i
  have hconst (a : ℝ) : (c a : A (D + 1)) ∈ blochSpace (P : ℝ) 1 := by
    intro i x
    change (a : ℂ) = 1 * (a : ℂ)
    rw [one_mul]
  have hBper : (↑B : A (D + 1)) ∈ blochSpace (P : ℝ) 1 := by
    rw [hB, base]
    let U := blochSpace (n := D + 1) (P : ℝ) 1
    have hsum : (∑ i, c (principalAxes i) * V i) ∈ U := by
      apply Submodule.sum_mem
      intro i _
      rw [← Algebra.smul_def]
      exact U.smul_mem _ (hv i)
    exact U.sub_mem (hconst z) hsum
  have hCper : C ∈ blochSpace (P : ℝ) 1 :=
    Submodule.sum_mem _ (fun i _ => hv i)
  have hax (i : Fin (D + 1)) :
      (calculus (D + 1)).partialD i (↑B : A (D + 1)) +
      c (principalAxes i) * (calculus (D + 1)).partialD i C = 0 := by
    rw [hB]
    exact scaledProfile_derivative_cancel z W hs i
  have hdiag (i : Fin (D + 1)) (x : X (D + 1)) :
      (dielectric (↑B : A (D + 1)) C principalAxes i).val x =
        ((z * (1 + ∑ j, (principalAxes i - principalAxes j) * W (x j)) : ℝ) : ℂ) := by
    rw [hB]
    exact scaledProfile_dielectric_eval z W hs i x
  have hreal (i : Fin (D + 1)) (x : X (D + 1)) :
      star ((dielectric (↑B : A (D + 1)) C principalAxes i).val x) =
      (dielectric (↑B : A (D + 1)) C principalAxes i).val x := by
    rw [hdiag]
    exact Complex.conj_ofReal _
  let H := ((D + 1 : ℕ) : ℝ) * (D : ℝ) * r
  have hmin : 0 < z * (1 - H) := mul_pos hz (sub_pos.mpr hsmall)
  have hbound (i : Fin (D + 1)) (x : X (D + 1)) :
      z * (1 - H) ≤ ((dielectric (↑B : A (D + 1)) C principalAxes i).val x).re ∧
      ((dielectric (↑B : A (D + 1)) C principalAxes i).val x).re ≤ z * (1 + H) := by
    rw [hdiag, Complex.ofReal_re]
    exact diagonalRealBounds hz W hb i x
  have hpos (i : Fin (D + 1)) (x : X (D + 1)) :
      0 < ((dielectric (↑B : A (D + 1)) C principalAxes i).val x).re :=
    hmin.trans_le (hbound i x).1
  have hFmax : electricOperator (calculus (D + 1)) F =
      mulD (↑B : A (D + 1)) C principalAxes F := by
    funext i
    apply Subtype.ext
    funext x
    change (electricOperator (calculus (D + 1)) F i).val x =
      (dielectric (↑B : A (D + 1)) C principalAxes i).val x * (F i).val x
    rw [hdiag]
    exact hEq i x
  let S := maxwellSolutionSpace (P : ℝ) (axialCharacter θ) (↑B : A (D + 1)) C principalAxes
  letI : FiniteDimensional ℝ S := by
    dsimp only [S]
    rw [axialCharacter_eq_coordinate hP' θ]
    exact finiteDimensional_maxwellSolutionSpace hP' (fun i => θ i / (P : ℝ))
      (↑B : A (D + 1)) C principalAxes (dielectric_mem_blochSpace_one hBper hCper principalAxes)
      hmin hreal hbound
  let g : S := ⟨F, mem_maxwellSolutionSpace.mpr ⟨hphase, hFmax⟩⟩
  letI : Nontrivial S := nontrivial_of_ne g 0 (fun hg => hF (congrArg Subtype.val hg))
  obtain ⟨t, ht₁, ht₂, G, hG, hGphase, hGmax, f, _, hfphase, hdiv, hdivL, _, heig⟩ :=
    hidden_symmetry_eigenpair hP' (axialCharacter_unit θ) B C (principalAxes (n := D + 1))
      (a := 0) (b := (D : ℝ)) (fun i => axisValue_bounds i)
      hBper hCper hax hreal hpos
  rw [hB] at hGmax hdivL
  letI := scaledScalarBlochEnergySpace_finite hP' θ z t W hs
  obtain ⟨μ, hμ, hsum, hrel⟩ :=
    scaled_hill_admission_of_eigencomponents hP' θ W hs hp hG hGphase hfphase hGmax heig hdiv hdivL
  refine ⟨t, fun i => θ i / (P : ℝ), μ, ⟨ht₁, ht₂⟩, hsum, hrel, ?_⟩
  intro i
  rw [show (P : ℝ) * (θ i / (P : ℝ)) = θ i by field_simp]
  exact hμ i

/-- The diagonal seed excludes every smooth physical electric mode on one closed
interval at arbitrary contrast cap. -/
theorem exists_smooth_diagonal_cell_exclusion (D : ℕ) (hD : 2 ≤ D)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P : ℕ) (W : ℝ →ᵇ ℝ) (a b : ℝ),
      0 < P ∧ Function.Periodic W (P : ℝ) ∧ ContDiff ℝ ∞ (W : ℝ → ℝ) ∧
      (∀ x, |W x| ≤ δ) ∧ 1 < a ∧ a < b ∧ b < 2 ∧
      ∀ (z : ℝ), z ∈ Icc a b → ∀ (θ : Vector (D + 1) ℝ) (F : Vector (D + 1) (A (D + 1))),
        (∀ i, F i ∈ blochSpace (P : ℝ) (axialCharacter θ)) →
        (∀ i x, (electricOperator (calculus (D + 1)) F i).val x =
          ((z * (1 + ∑ j, (principalAxes i - principalAxes j) * W (x j)) : ℝ) : ℂ) *
            (F i).val x) → F = 0 := by
  let M : ℝ := ((D + 1 : ℕ) : ℝ) * (D : ℝ)
  have hM : 0 < M := by
    have : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    dsimp [M]
    positivity
  let r := min δ (1 / (2 * M))
  have hr : 0 < r := lt_min hδ (by positivity)
  have hsmall : M * r < 1 := by
    calc
      _ ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left (min_le_right ..) hM.le
      _ = 1 / 2 := by field_simp
      _ < _ := by norm_num
  obtain ⟨P, hP, W, hp, a, b, hs, hW, ha, hab, hb, hgap⟩ :=
    exists_hill_seed_small D hD hr
  refine ⟨P, W, a, b, hP, hp, hs, fun x => (hW x).trans (min_le_left ..), ha, hab, hb, ?_⟩
  intro z hz θ F hphase hEq
  by_contra hF
  have hz₀ : 0 < z := by linarith [hz.1]
  exact hgap z hz (hill_admitted_of_smooth_diagonal_mode hP W hs hp hz₀ hr.le hW hsmall θ F hF hphase hEq)

end MaxwellND.Smooth
