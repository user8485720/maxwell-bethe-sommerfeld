import MaxwellND.Operator
import Maxwell.Counterexample

/-! The three-dimensional Hodge star intertwines the two magnetic Maxwell graphs. -/

noncomputable section

namespace MaxwellND.Three

open scoped BigOperators
open MeasureTheory

/-- Hodge star from magnetic-vector coefficients to flux coefficients. -/
def toFlux (H : Maxwell.Field) : TwoForm 3 :=
  WithLp.toLp 2 (fun (i, j) =>
    (![![0, H 2, -H 1], ![-H 2, 0, H 0], ![H 1, -H 0, 0]] :
      Fin 3 → Fin 3 → Maxwell.ScalarL2) i j)

/-- The inverse Hodge star on alternating fluxes. -/
def toVector (B : TwoForm 3) : Maxwell.Field :=
  WithLp.toLp 2 ![B (1, 2), B (2, 0), B (0, 1)]

@[simp] theorem toFlux_apply (H : Maxwell.Field) (i j : Fin 3) :
    toFlux H (i,j) =
      (![![0, H 2, -H 1], ![-H 2, 0, H 0], ![H 1, -H 0, 0]] :
        Fin 3 → Fin 3 → Maxwell.ScalarL2) i j := rfl

@[simp] theorem toVector_apply (B : TwoForm 3) (i : Fin 3) :
    toVector B i = (![B (1, 2), B (2, 0), B (0, 1)] : Fin 3 → Maxwell.ScalarL2) i := rfl

theorem toFlux_skew (H : Maxwell.Field) (i j : Fin 3) :
    toFlux H (i,j) = -toFlux H (j,i) := by
  fin_cases i <;> fin_cases j <;> simp

@[simp] theorem toVector_toFlux (H : Maxwell.Field) : toVector (toFlux H) = H := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp

theorem toFlux_toVector {B : TwoForm 3} (hB : ∀ i j, B (i,j) = -B (j,i)) :
    toFlux (toVector B) = B := by
  have hdiag (i : Fin 3) : B (i,i) = 0 := by
    have h := hB i i
    have hs : (2 : ℂ) • B (i,i) = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
  apply PiLp.ext
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [hdiag]
  all_goals exact (hB _ _).symm

theorem solenoidal_iff_coordinate (H : Maxwell.Field) :
    H ∈ Maxwell.solenoidalSpace ↔ ∀ φ : Test 3,
      testPairing (partialTest 0 φ) (H 0) + testPairing (partialTest 1 φ) (H 1) +
        testPairing (partialTest 2 φ) (H 2) = 0 := by
  rw [Maxwell.mem_solenoidalSpace_iff]
  simp [Maxwell.testGradient, PiLp.inner_apply, Fin.sum_univ_three, testPairing,
    show Maxwell.partialTest = (partialTest (n := 3)) by rfl]

theorem closed_toFlux_iff (H : Maxwell.Field) :
    Closed (toFlux H) ↔ H ∈ Maxwell.solenoidalSpace := by
  rw [solenoidal_iff_coordinate]
  constructor
  · intro h φ
    simpa using h.2 0 1 2 φ
  · intro h
    refine ⟨toFlux_skew H, ?_⟩
    intro i j k φ
    have hh := h φ
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [testPairing, inner_neg_right] at hh ⊢ <;>
      first | linear_combination hh | linear_combination -hh

theorem exterior_toFlux_iff (E H : Maxwell.Field) :
    WeakExterior E (toFlux H) ↔ Maxwell.WeakCurl E H := by
  constructor
  · intro h i φ
    have hi := h (i + 1) (i + 2) φ
    fin_cases i <;> simpa [testPairing,
      show Maxwell.partialTest = (partialTest (n := 3)) by rfl] using hi
  · intro h i j φ
    have h0 := h 0 φ
    have h1 := h 1 φ
    have h2 := h 2 φ
    fin_cases i <;> fin_cases j <;>
      simp [testPairing, inner_neg_right, show Maxwell.partialTest = (partialTest (n := 3)) by rfl]
        at h0 h1 h2 ⊢ <;> first | linear_combination h0 | linear_combination -h0 |
          linear_combination h1 | linear_combination -h1 |
          linear_combination h2 | linear_combination -h2

theorem codifferential_toFlux_iff (H E : Maxwell.Field) :
    WeakCodifferential (toFlux H) E ↔ Maxwell.WeakCurl H E := by
  unfold WeakCodifferential Maxwell.WeakCurl
  constructor <;> intro h j φ <;> have hh := h j φ <;> fin_cases j <;>
    simp [testPairing, Fin.sum_univ_three, inner_neg_right, sub_eq_add_neg,
      show Maxwell.partialTest = (partialTest (n := 3)) by rfl] at hh ⊢ <;>
    linear_combination hh

theorem toFlux_norm (H : Maxwell.Field) : ‖toFlux H‖ = Real.sqrt 2 * ‖H‖ := by
  have hs : ‖toFlux H‖ ^ 2 = 2 * ‖H‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three]
    ring
  have hsq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [norm_nonneg (toFlux H), mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg H),
    show (Real.sqrt 2 * ‖H‖)^2 = 2 * ‖H‖^2 by rw [mul_pow, hsq]]

/-- The Hodge star as a complex linear bijection of the physical spaces. -/
def fluxEquiv : Maxwell.Solenoidal ≃ₗ[ℂ] ClosedTwoForm 3 where
  toFun H := ⟨toFlux H.val, (closed_toFlux_iff H.val).2 H.property⟩
  invFun B := ⟨toVector B.val, by
    apply (closed_toFlux_iff _).1
    rw [toFlux_toVector B.property.1]
    exact B.property⟩
  left_inv H := Subtype.ext (toVector_toFlux H.val)
  right_inv B := Subtype.ext (toFlux_toVector B.property.1)
  map_add' H K := by
    apply Subtype.ext
    change toFlux (H.val + K.val) = toFlux H.val + toFlux K.val
    apply PiLp.ext
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [PiLp.add_apply] <;> abel
  map_smul' a H := by
    apply Subtype.ext
    change toFlux (a • H.val) = a • toFlux H.val
    apply PiLp.ext
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [PiLp.smul_apply, smul_neg]

theorem fluxEquiv_norm (H : Maxwell.Solenoidal) :
    ‖fluxEquiv H‖ = Real.sqrt 2 * ‖H‖ := toFlux_norm H.val

/-- The Hodge star and its inverse are bounded maps on the physical spaces. -/
def continuousFluxEquiv : Maxwell.Solenoidal ≃L[ℂ] ClosedTwoForm 3 where
  toLinearEquiv := fluxEquiv
  continuous_toFun := (fluxEquiv.toLinearMap.mkContinuous (Real.sqrt 2)
    (fun H => (fluxEquiv_norm H).le)).continuous
  continuous_invFun := (fluxEquiv.symm.toLinearMap.mkContinuous ((Real.sqrt 2)⁻¹)
    (fun B => by
      change ‖fluxEquiv.symm B‖ ≤ (Real.sqrt 2)⁻¹ * ‖B‖
      have h := fluxEquiv_norm (fluxEquiv.symm B)
      rw [fluxEquiv.apply_symm_apply] at h
      rw [h, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul])).continuous

theorem graph_fluxEquiv_iff (ε : Maxwell.Space → ℝ) (H F : Maxwell.Solenoidal) :
    MagneticGraph ε (fluxEquiv H) (fluxEquiv F) ↔ Maxwell.MagneticGraph ε H F := by
  unfold MagneticGraph Maxwell.MagneticGraph
  simp only [show ∀ X : Maxwell.Solenoidal, (fluxEquiv X).val = toFlux X.val from fun _ => rfl,
    codifferential_toFlux_iff, exterior_toFlux_iff]
  rfl

theorem shifted_fluxEquiv_iff (ε : Maxwell.Space → ℝ) (z : ℝ) (H F : Maxwell.Solenoidal) :
    ShiftedGraph ε z (fluxEquiv H) (fluxEquiv F) ↔ Maxwell.ShiftedGraph ε z H F := by
  unfold ShiftedGraph Maxwell.ShiftedGraph
  rw [← map_smul, ← map_add, graph_fluxEquiv_iff]

theorem resolvent_iff (ε : Maxwell.Space → ℝ) (z : ℝ) :
    RealResolvent ε z ↔ Maxwell.RealResolvent ε z := by
  let U := continuousFluxEquiv
  have hshift (H F : Maxwell.Solenoidal) :
      ShiftedGraph ε z (U H) (U F) ↔ Maxwell.ShiftedGraph ε z H F :=
    shifted_fluxEquiv_iff ε z H F
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨U.symm.toContinuousLinearMap.comp (R.comp U.toContinuousLinearMap), ?_⟩
    intro H F
    rw [← hshift, hR]
    change R (U F) = U H ↔ U.symm (R (U F)) = H
    exact U.symm_apply_eq.symm
  · rintro ⟨R, hR⟩
    refine ⟨U.toContinuousLinearMap.comp (R.comp U.symm.toContinuousLinearMap), ?_⟩
    intro H F
    have hh := hshift (U.symm H) (U.symm F)
    simp only [U.apply_symm_apply] at hh
    rw [hh, hR]
    change R (U.symm F) = U.symm H ↔ U (R (U.symm F)) = H
    exact ⟨fun h => h ▸ U.apply_symm_apply H,
      fun h => U.injective (h.trans (U.apply_symm_apply H).symm)⟩

theorem realSpectrum_eq (ε : Maxwell.Space → ℝ) :
    RealSpectrum ε = Maxwell.RealSpectrum ε := by
  ext z
  exact not_congr (resolvent_iff ε z)

end MaxwellND.Three

#print axioms MaxwellND.Three.realSpectrum_eq
