import Maxwell.Operator
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Change of spatial scale on the whole-space Maxwell operator -/

noncomputable section
namespace Maxwell
open MeasureTheory

private def dilMap (a : ℝˣ) : Space ≃L[ℝ] Space :=
  (LinearEquiv.smulOfUnit (M := Space) a).toContinuousLinearEquiv

private def dilTest (a : ℝˣ) (φ : Test) : Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dilMap a) φ

private theorem dil_mem (a : ℝˣ) (f : ScalarL2) : MemLp (fun x : Space => f ((a : ℝ) • x)) 2 volume := by
  apply MemLp.comp_of_map (hf := (measurable_const_smul (a : ℝ)).aemeasurable)
  rw [Measure.map_addHaar_smul volume a.ne_zero]
  exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top

/-- Unnormalized pullback `f(x) ↦ f(ax)` of a complex `L²` equivalence class. -/
private def dilScalar (a : ℝˣ) (f : ScalarL2) : ScalarL2 :=
  (dil_mem a f).toLp _

private theorem dilScalar_ae (a : ℝˣ) (f : ScalarL2) :
    ⇑(dilScalar a f) =ᵐ[volume] fun x : Space => f ((a : ℝ) • x) := (dil_mem a f).coeFn_toLp

private theorem dil_ae {p : Space → Prop} (a : ℝˣ) (h : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ x ∂volume, p ((a : ℝ) • x) := (Measure.quasiMeasurePreserving_smul volume a.ne_zero).tendsto_ae h

private theorem dilScalar_add (a : ℝˣ) (f g : ScalarL2) : dilScalar a (f + g) = dilScalar a f + dilScalar a g := by
  apply Lp.ext
  filter_upwards [dilScalar_ae a (f + g), dil_ae a (Lp.coeFn_add f g),
    Lp.coeFn_add (dilScalar a f) (dilScalar a g), dilScalar_ae a f, dilScalar_ae a g] with x h₁ h₂ h₃ h₄ h₅
  exact h₁.trans (h₂.trans (by simp only [h₃, Pi.add_apply, h₄, h₅]))

private theorem dilScalar_smul (a : ℝˣ) (b : ℂ) (f : ScalarL2) : dilScalar a (b • f) = b • dilScalar a f := by
  apply Lp.ext
  filter_upwards [dilScalar_ae a (b • f), dil_ae a (Lp.coeFn_smul b f),
    Lp.coeFn_smul b (dilScalar a f), dilScalar_ae a f] with x h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans (by simp only [h₃, Pi.smul_apply, h₄]))

private theorem dilScalar_inv (a : ℝˣ) (f : ScalarL2) : dilScalar a⁻¹ (dilScalar a f) = f := by
  apply Lp.ext
  filter_upwards [dilScalar_ae a⁻¹ (dilScalar a f), dil_ae a⁻¹ (dilScalar_ae a f)] with x hx hy
  simpa only [smul_smul, Units.mul_inv, one_smul] using hx.trans hy

private def dilJac (a : ℝˣ) : ℝ := |((a : ℝ) ^ Module.finrank ℝ Space)⁻¹|

private theorem dil_inner (a : ℝˣ) (f g : ScalarL2) :
    inner ℂ (dilScalar a f) (dilScalar a g) = (dilJac a : ℂ) * inner ℂ f g := by
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x : Space, inner ℂ (f ((a : ℝ) • x)) (g ((a : ℝ) • x)) := by
      apply integral_congr_ae
      filter_upwards [dilScalar_ae a f, dilScalar_ae a g] with x h₁ h₂
      rw [h₁,h₂]
    _ = _ := Measure.integral_comp_smul volume (fun x : Space => inner ℂ (f x) (g x)) (a : ℝ)

private theorem dil_testL2 (a : ℝˣ) (φ : Test) :
    (dilTest a φ).toLp 2 volume = dilScalar a (φ.toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [(dilTest a φ).coeFn_toLp 2 volume, dilScalar_ae a (φ.toLp 2 volume),
    dil_ae a (φ.coeFn_toLp 2 volume)] with x hx hy hz
  exact hx.trans (hy.trans hz).symm

private theorem dil_inner_test (a : ℝˣ) (φ : Test) (f : ScalarL2) :
    inner ℂ (φ.toLp 2 volume) (dilScalar a f) =
    (dilJac a : ℂ) * inner ℂ ((dilTest a⁻¹ φ).toLp 2 volume) f := by
  have hφ : dilScalar a ((dilTest a⁻¹ φ).toLp 2 volume) = φ.toLp 2 volume := by
    rw [dil_testL2]
    simpa only [inv_inv] using dilScalar_inv a⁻¹ (φ.toLp 2 volume)
  rw [← dil_inner a ((dilTest a⁻¹ φ).toLp 2 volume) f, hφ]

private theorem dilTest_partial (a : ℝˣ) (i : Fin 3) (φ : Test) :
    partialTest i (dilTest a φ) = (a : ℝ) • dilTest a (partialTest i φ) := by
  change LineDeriv.lineDerivOp (Pi.single i 1 : Space)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dilMap a) φ) = _
  rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
  change SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dilMap a)
    (LineDeriv.lineDerivOp ((a : ℝ) • (Pi.single i 1 : Space)) φ) = _
  rw [LineDeriv.lineDerivOp_left_smul, map_smul]
  rfl


private def dilField (a : ℝˣ) (u : Field) : Field :=
  WithLp.toLp 2 (fun i => dilScalar a (u i))

private theorem dilField_add (a : ℝˣ) (u v : Field) :
    dilField a (u + v) = dilField a u + dilField a v := by
  apply PiLp.ext
  intro i
  simpa only [dilField, PiLp.add_apply] using dilScalar_add a (u i) (v i)

private theorem dilField_smul (a : ℝˣ) (b : ℂ) (u : Field) :
    dilField a (b • u) = b • dilField a u := by
  apply PiLp.ext
  intro i
  simpa only [dilField, PiLp.smul_apply] using dilScalar_smul a b (u i)

private theorem dilField_inv (a : ℝˣ) (u : Field) :
    dilField a⁻¹ (dilField a u) = u := by
  apply PiLp.ext
  intro i
  exact dilScalar_inv a (u i)

private theorem norm_dilField (a : ℝˣ) (u : Field) :
    ‖dilField a u‖ = Real.sqrt (dilJac a) * ‖u‖ := by
  have hi : inner ℂ (dilField a u) (dilField a u) =
      (dilJac a : ℂ) * inner ℂ u u := by
    simp only [PiLp.inner_apply, dilField, dil_inner, Finset.mul_sum]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (dilField a u), norm_eq_sqrt_re_inner (𝕜 := ℂ) u, hi]
  change Real.sqrt (((dilJac a : ℂ) * inner ℂ u u).re) =
    Real.sqrt (dilJac a) * Real.sqrt (inner ℂ u u).re
  have hJ : 0 ≤ dilJac a := abs_nonneg _
  rw [Complex.re_ofReal_mul, Real.sqrt_mul hJ]

private theorem dilTest_partial_inv (a : ℝˣ) (i : Fin 3) (φ : Test) :
    dilTest a⁻¹ (partialTest i φ) = ((a : ℝ) : ℂ) • partialTest i (dilTest a⁻¹ φ) := by
  have h : (a : ℝ) * (↑a⁻¹ : ℝ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [dilTest_partial]
  ext x
  simp only [SchwartzMap.smul_apply, Complex.real_smul, smul_eq_mul,
    ← mul_assoc, ← Complex.ofReal_mul, h, Complex.ofReal_one, one_mul]

private theorem inner_partial_dil (a : ℝˣ) (i : Fin 3) (φ : Test) (f : ScalarL2) :
    inner ℂ ((partialTest i φ).toLp 2 volume) (dilScalar a f) =
      ((dilJac a : ℂ) * ((a : ℝ) : ℂ)) *
        inner ℂ ((partialTest i (dilTest a⁻¹ φ)).toLp 2 volume) f := by
  rw [dil_inner_test, dilTest_partial_inv]
  have e := map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Space))
    ((a : ℝ) : ℂ) (partialTest i (dilTest a⁻¹ φ))
  change (((a : ℝ) : ℂ) • partialTest i (dilTest a⁻¹ φ)).toLp 2 volume =
    ((a : ℝ) : ℂ) • (partialTest i (dilTest a⁻¹ φ)).toLp 2 volume at e
  rw [e, inner_smul_left, Complex.conj_ofReal, mul_assoc]

private theorem weakCurl_dilField {u c : Field} (h : WeakCurl u c) (a : ℝˣ) :
    WeakCurl (dilField a u) (((a : ℝ) : ℂ) • dilField a c) := by
  intro i φ
  simp only [PiLp.smul_apply, dilField, inner_smul_right, inner_partial_dil,
    dil_inner_test a φ, h i (dilTest a⁻¹ φ)]
  ring

private theorem dilField_mem {u : Field} (hu : u ∈ solenoidalSpace) (a : ℝˣ) :
    dilField a u ∈ solenoidalSpace := by
  apply (mem_solenoidalSpace_iff _).2
  intro φ
  have hh := (mem_solenoidalSpace_iff _).1 hu (dilTest a⁻¹ φ)
  rw [PiLp.inner_apply] at hh ⊢
  change ∑ i, inner ℂ ((partialTest i (dilTest a⁻¹ φ)).toLp 2 volume) (u i) = 0 at hh
  change ∑ i, inner ℂ ((partialTest i φ).toLp 2 volume) (dilScalar a (u i)) = 0
  simp only [inner_partial_dil, ← Finset.mul_sum, hh, mul_zero]

private def dilSol (a : ℝˣ) (u : Solenoidal) : Solenoidal :=
  ⟨dilField a u.val, dilField_mem u.property a⟩

private def dilSolLinear (a : ℝˣ) : Solenoidal ≃ₗ[ℂ] Solenoidal where
  toFun := dilSol a
  invFun := dilSol a⁻¹
  left_inv u := Subtype.ext (dilField_inv a u.val)
  right_inv u := Subtype.ext (by simpa only [inv_inv] using dilField_inv a⁻¹ u.val)
  map_add' u v := Subtype.ext (dilField_add a u.val v.val)
  map_smul' b u := Subtype.ext (dilField_smul a b u.val)

private theorem continuous_dilSol (a : ℝˣ) : Continuous (dilSol a) :=
  ((dilSolLinear a).toLinearMap.mkContinuous (Real.sqrt (dilJac a)) fun u =>
    (norm_dilField a u.val).le).continuous

/-- Spatial pullback by `x ↦ a • x` as a bounded invertible map of solenoidal fields. -/
def dilation (a : ℝˣ) : Solenoidal ≃L[ℂ] Solenoidal where
  toLinearEquiv := dilSolLinear a
  continuous_toFun := continuous_dilSol a
  continuous_invFun := continuous_dilSol a⁻¹

/-- Each component of the spatial pullback is composition by the dilation almost everywhere. -/
theorem dilation_ae_apply (a : ℝˣ) (u : Solenoidal) (i : Fin 3) :
    ∀ᵐ x ∂volume, (dilation a u).val i x = u.val i ((a : ℝ) • x) :=
  dilScalar_ae a (u.val i)

private theorem dilation_inv (a : ℝˣ) (u : Solenoidal) :
    dilation a⁻¹ (dilation a u) = u :=
  (dilation a).symm_apply_apply u

private theorem inversePermittivity_dilField {ε : Space → ℝ} {c q : Field}
    (h : InversePermittivity ε c q) (a : ℝˣ) :
    InversePermittivity (fun x => ε ((a : ℝ) • x)) (dilField a c) (dilField a q) := by
  intro i
  filter_upwards [dilScalar_ae a (q i), dilScalar_ae a (c i), dil_ae a (h i)] with x hq hc hx
  change dilScalar a (q i) x = ((ε ((a : ℝ) • x) : ℂ))⁻¹ * dilScalar a (c i) x
  rw [hq, hc, hx]

/-- Spatial dilation multiplies the curl--curl graph value by the square of the scale. -/
protected theorem MagneticGraph.dilate {ε : Space → ℝ} {u f : Solenoidal}
    (h : MagneticGraph ε u f) (a : ℝˣ) :
    MagneticGraph (fun x => ε ((a : ℝ) • x)) (dilation a u)
      ((((a : ℝ) ^ 2 : ℝ) : ℂ) • dilation a f) := by
  obtain ⟨c, q, hc, hq, hf⟩ := h
  refine ⟨((a : ℝ) : ℂ) • dilField a c, ((a : ℝ) : ℂ) • dilField a q,
    weakCurl_dilField hc a, (inversePermittivity_dilField hq a).smul _, ?_⟩
  change WeakCurl (((a : ℝ) : ℂ) • dilField a q)
    ((((a : ℝ) ^ 2 : ℝ) : ℂ) • dilField a f.val)
  rw [Complex.ofReal_pow, pow_two]
  simpa only [smul_smul] using (weakCurl_dilField hf a).smul ((a : ℝ) : ℂ)

/-- The dilated graph is exactly the transported original graph. -/
theorem magneticGraph_dilation_iff (ε : Space → ℝ) (a : ℝˣ) (u f : Solenoidal) :
    MagneticGraph (fun x => ε ((a : ℝ) • x)) (dilation a u)
      ((((a : ℝ) ^ 2 : ℝ) : ℂ) • dilation a f) ↔ MagneticGraph ε u f := by
  constructor
  · intro h
    have hk := h.dilate a⁻¹
    have he : (fun x : Space => ε ((a : ℝ) • ((↑a⁻¹ : ℝ) • x))) = ε := by
      funext x
      simp only [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
    have hcoeff : (((↑a⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) * (((a : ℝ) ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_pow, Complex.ofReal_one]
    change MagneticGraph (fun x : Space => ε ((a : ℝ) • ((↑a⁻¹ : ℝ) • x))) _ _ at hk
    rw [he] at hk
    simpa only [map_smul, dilation_inv, smul_smul, hcoeff, one_smul] using hk
  · exact fun h => h.dilate a

/-- Both the spectral shift and the source scale quadratically under dilation. -/
theorem shiftedGraph_dilation_iff (ε : Space → ℝ) (a : ℝˣ) (z : ℝ) (u f : Solenoidal) :
    ShiftedGraph (fun x => ε ((a : ℝ) • x)) ((a : ℝ) ^ 2 * z) (dilation a u)
      ((((a : ℝ) ^ 2 : ℝ) : ℂ) • dilation a f) ↔ ShiftedGraph ε z u f := by
  simpa only [ShiftedGraph, map_add, map_smul, smul_add, smul_smul, Complex.ofReal_mul] using
    magneticGraph_dilation_iff ε a u (f + (z : ℂ) • u)

/-- Transport of the bounded resolvent, including its full domain and range. -/
theorem realResolvent_dilation_iff (ε : Space → ℝ) (a : ℝˣ) (z : ℝ) :
    RealResolvent (fun x => ε ((a : ℝ) • x)) ((a : ℝ) ^ 2 * z) ↔ RealResolvent ε z := by
  let D := dilation a
  let k : ℂ := ((a : ℝ) ^ 2 : ℝ)
  have hk : k ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ a.ne_zero)
  constructor
  · rintro ⟨R, hR⟩
    let Q := D.symm.toContinuousLinearMap.comp (R.comp (k • D.toContinuousLinearMap))
    refine ⟨Q, fun u f => ?_⟩
    rw [← shiftedGraph_dilation_iff ε a z u f, hR]
    change R (k • D f) = D u ↔ D.symm (R (k • D f)) = u
    exact D.symm_apply_eq.symm
  · rintro ⟨R, hR⟩
    let Q := D.toContinuousLinearMap.comp (R.comp (k⁻¹ • D.symm.toContinuousLinearMap))
    refine ⟨Q, fun u f => ?_⟩
    have hh := shiftedGraph_dilation_iff ε a z (D.symm u) (k⁻¹ • D.symm f)
    change ShiftedGraph (fun x => ε ((a : ℝ) • x)) ((a : ℝ) ^ 2 * z) (D (D.symm u))
      (k • D (k⁻¹ • D.symm f)) ↔ ShiftedGraph ε z (D.symm u) (k⁻¹ • D.symm f) at hh
    rw [map_smul, D.apply_symm_apply, D.apply_symm_apply, smul_smul, mul_inv_cancel₀ hk,
      one_smul] at hh
    rw [hh, hR]
    change R (k⁻¹ • D.symm f) = D.symm u ↔ D (R (k⁻¹ • D.symm f)) = u
    exact ⟨fun h => h ▸ D.apply_symm_apply u,
      fun h => D.injective (h.trans (D.apply_symm_apply u).symm)⟩

/-- A squared frequency belongs to the spectrum exactly when its dilate belongs
to the spectrum of the dilated coefficient. -/
theorem mem_realSpectrum_dilation_iff (ε : Space → ℝ) (a : ℝˣ) (z : ℝ) :
    (a : ℝ) ^ 2 * z ∈ RealSpectrum (fun x => ε ((a : ℝ) • x)) ↔ z ∈ RealSpectrum ε :=
  not_congr (realResolvent_dilation_iff ε a z)

/-- Compressing the spatial coefficient by a positive scale multiplies the
entire squared-frequency spectrum by that scale squared. -/
theorem realSpectrum_dilation (ε : Space → ℝ) (d : ℝ) (hd : 0 < d) :
    RealSpectrum (fun x => ε (d • x)) = (fun z => d ^ 2 * z) '' RealSpectrum ε := by
  let a : ℝˣ := Units.mk0 d hd.ne'
  ext z
  constructor
  · intro hz
    have he : d ^ 2 * (z / d ^ 2) = z := by
      rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')]
    refine ⟨z / d ^ 2, ?_, he⟩
    have hh := mem_realSpectrum_dilation_iff ε a (z / d ^ 2)
    change d ^ 2 * (z / d ^ 2) ∈ RealSpectrum (fun x => ε (d • x)) ↔ _ at hh
    exact hh.mp (he.symm ▸ hz)
  · rintro ⟨s, hs, rfl⟩
    exact (mem_realSpectrum_dilation_iff ε a s).mpr hs

end Maxwell
