import MaxwellND.DiagonalCellExclusion

/-! Spatial dilation of the actual smooth electric Maxwell equation. -/

noncomputable section

namespace MaxwellND.Smooth

open Set
open scoped BoundedContinuousFunction ContDiff

variable {n : ℕ}

/-- Pull a smooth scalar field back along spatial multiplication by \(r\). -/
def dilateSmooth (r : ℝ) : A n →ₗ[ℝ] A n where
  toFun u := ⟨fun x => u.val (r • x), (smooth u).comp (contDiff_const_smul r)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem dilateSmooth_apply (r : ℝ) (u : A n) (x : X n) :
    (dilateSmooth r u).val x = u.val (r • x) := rfl

/-- A coordinate derivative of a pulled-back field acquires one factor \(r\). -/
theorem partial_dilateSmooth (r : ℝ) (u : A n) (i : Fin n) :
    (calculus n).partialD i (dilateSmooth r u) =
      r • dilateSmooth r ((calculus n).partialD i u) := by
  apply Subtype.ext
  funext x
  let L : X n →L[ℝ] X n := r • ContinuousLinearMap.id ℝ (X n)
  change (fderiv ℝ (u.val ∘ L) x) (dir i) =
    r • (fderiv ℝ u.val (L x)) (dir i)
  rw [fderiv_comp x (differentiable u (L x)) L.differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ u.val (L x)) (r • dir i) = _
  exact (fderiv ℝ u.val (L x)).map_smul r _

/-- The actual electric operator is second order under spatial dilation. -/
theorem electricOperator_dilateSmooth (r : ℝ) (F : Vector n (A n)) (i : Fin n) :
    electricOperator (calculus n) (fun j => dilateSmooth r (F j)) i =
      r ^ 2 • dilateSmooth r (electricOperator (calculus n) F i) := by
  have he (j : Fin n) :
      exteriorOne (calculus n) (fun k => dilateSmooth r (F k)) i j =
        r • dilateSmooth r (exteriorOne (calculus n) F i j) := by
    simp only [exteriorOne, partial_dilateSmooth, map_sub, smul_sub]
  simp only [electricOperator, he, Derivation.map_smul, partial_dilateSmooth, smul_smul, map_sum,
    Finset.smul_sum, pow_two]

/-- The lattice multiplier is unchanged when the period and spatial dilation
are reciprocal. -/
theorem dilateSmooth_mem_blochSpace {r T : ℝ} {ρ : Vector n ℂ} {u : A n}
    (hu : u ∈ blochSpace T ρ) {T' : ℝ} (hT : r * T' = T) :
    dilateSmooth r u ∈ blochSpace T' ρ := by
  intro i x
  change u.val (r • (x + T' • dir i)) = ρ i * u.val (r • x)
  rw [smul_add, smul_smul, hT]
  exact hu i (r • x)

theorem dilateSmooth_injective {r : ℝ} (hr : r ≠ 0) :
    Function.Injective (dilateSmooth (n := n) r) := by
  intro u v h
  apply Subtype.ext
  funext x
  have hx := congrArg (fun f : A n => f.val (r⁻¹ • x)) h
  simpa only [dilateSmooth_apply, smul_smul, mul_inv_cancel₀ hr, one_smul] using hx

/-- The native profile \(W\) pulled back to period one. -/
def unitProfile (P : ℝ) (W : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  W.compContinuous ⟨fun x => P * x, continuous_const.mul continuous_id⟩

@[simp] theorem unitProfile_apply (P : ℝ) (W : ℝ →ᵇ ℝ) (x : ℝ) :
    unitProfile P W x = W (P * x) := rfl

theorem unitProfile_periodic {P : ℝ} {W : ℝ →ᵇ ℝ} (hW : Function.Periodic W P) :
    Function.Periodic (unitProfile P W) 1 := by
  intro x
  rw [unitProfile_apply, unitProfile_apply, mul_add, mul_one, hW]

theorem unitProfile_smooth (P : ℝ) {W : ℝ →ᵇ ℝ} (hW : ContDiff ℝ ∞ (W : ℝ → ℝ)) :
    ContDiff ℝ ∞ (unitProfile P W : ℝ → ℝ) :=
  hW.comp (contDiff_const.mul contDiff_id)

variable {D : ℕ}

/-- At unit period, the native squared energy \(z\) becomes \(P^2z\);
the same axis-wise Bloch phases describe both fields. -/
theorem unit_diagonal_mode_eq_zero {P : ℝ} (hP : 0 < P) (W : ℝ →ᵇ ℝ) (z : ℝ)
    (hexclude : ∀ (θ : Vector (D + 1) ℝ) (F : Vector (D + 1) (A (D + 1))),
      (∀ i, F i ∈ blochSpace P (axialCharacter θ)) →
      (∀ i x, (electricOperator (calculus (D + 1)) F i).val x =
        ((z * (1 + ∑ j, (principalAxes i - principalAxes j) * W (x j)) : ℝ) : ℂ) *
          (F i).val x) → F = 0)
    (θ : Vector (D + 1) ℝ) (F : Vector (D + 1) (A (D + 1)))
    (hphase : ∀ i, F i ∈ blochSpace 1 (axialCharacter θ))
    (hEq : ∀ i x, (electricOperator (calculus (D + 1)) F i).val x =
      ((P ^ 2 * z * (1 + ∑ j, (principalAxes i - principalAxes j) *
        unitProfile P W (x j)) : ℝ) : ℂ) * (F i).val x) : F = 0 := by
  let G : Vector (D + 1) (A (D + 1)) := fun i => dilateSmooth P⁻¹ (F i)
  have hGphase (i : Fin (D + 1)) : G i ∈ blochSpace P (axialCharacter θ) :=
    dilateSmooth_mem_blochSpace (hphase i) (by field_simp)
  have hGzero : G = 0 := by
    apply hexclude θ G hGphase
    intro i x
    change (electricOperator (calculus (D + 1))
      (fun j => dilateSmooth P⁻¹ (F j)) i).val x = _
    rw [electricOperator_dilateSmooth]
    change ((P⁻¹ ^ 2 : ℝ) : ℂ) *
      (electricOperator (calculus (D + 1)) F i).val (P⁻¹ • x) = _
    rw [hEq]
    have hprofile (j : Fin (D + 1)) : unitProfile P W ((P⁻¹ • x) j) = W (x j) := by
      change W (P * (P⁻¹ * x j)) = W (x j)
      rw [← mul_assoc, mul_inv_cancel₀ hP.ne', one_mul]
    simp only [hprofile, Complex.ofReal_mul]
    have hfactor : ((P⁻¹ ^ 2 : ℝ) : ℂ) * ((P ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast (by field_simp : P⁻¹ ^ 2 * P ^ 2 = 1)
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hfactor, one_mul]
    rfl
  funext i
  apply dilateSmooth_injective (inv_ne_zero hP.ne')
  have hi := congrFun hGzero i
  change dilateSmooth P⁻¹ (F i) = 0 at hi
  simpa only [map_zero] using hi

/-- The native Hill grating supplies a smooth period-one diagonal seed with a
nondegenerate positive closed squared-energy window. -/
theorem exists_smooth_unit_diagonal_cell_exclusion (D : ℕ) (hD : 2 ≤ D)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (W : ℝ →ᵇ ℝ) (a b : ℝ),
      Function.Periodic W 1 ∧ ContDiff ℝ ∞ (W : ℝ → ℝ) ∧
      (∀ x, |W x| ≤ δ) ∧ 0 < a ∧ a < b ∧
      ∀ (z : ℝ), z ∈ Icc a b → ∀ (θ : Vector (D + 1) ℝ) (F : Vector (D + 1) (A (D + 1))),
        (∀ i, F i ∈ blochSpace 1 (axialCharacter θ)) →
        (∀ i x, (electricOperator (calculus (D + 1)) F i).val x =
          ((z * (1 + ∑ j, (principalAxes i - principalAxes j) * W (x j)) : ℝ) : ℂ) *
            (F i).val x) → F = 0 := by
  obtain ⟨P, W, a, b, hP, hp, hs, hW, ha, hab, _, hgap⟩ :=
    exists_smooth_diagonal_cell_exclusion D hD hδ
  have hP' : 0 < (P : ℝ) := by exact_mod_cast hP
  have hsquare : 0 < (P : ℝ)^2 := by positivity
  refine ⟨unitProfile P W, (P : ℝ)^2*a, (P : ℝ)^2*b, unitProfile_periodic hp,
    unitProfile_smooth P hs, fun x => hW _, mul_pos hsquare (by linarith),
    mul_lt_mul_of_pos_left hab hsquare, ?_⟩
  intro Z hZ θ F hphase hEq
  let z := Z / ((P : ℝ)^2)
  have hz : z ∈ Icc a b := ⟨(le_div_iff₀ hsquare).2 (by simpa [mul_comm] using hZ.1),
    (div_le_iff₀ hsquare).2 (by simpa [mul_comm] using hZ.2)⟩
  have henergy : (P : ℝ)^2 * z = Z := by dsimp [z]; field_simp
  apply unit_diagonal_mode_eq_zero hP' W z (hgap z hz) θ F hphase
  simpa only [henergy] using hEq

end MaxwellND.Smooth
