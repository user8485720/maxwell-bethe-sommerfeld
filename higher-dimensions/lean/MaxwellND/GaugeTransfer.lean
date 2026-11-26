import MaxwellND.CellProfiles

/-! The interior Bloch gauge on a unit cell. The phase itself is allowed to
jump across a face. Multiplying by a mask that vanishes on a face collar
removes the jump, yielding a smooth periodic complex cutoff. -/

noncomputable section
namespace MaxwellND.Cell

open Filter Set MeasureTheory
open scoped Topology ContDiff

local instance gaugeCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {n : ℕ}

def unitRepresentative (q : Torus n) : Symbol.Wavevector n :=
  fun i => ((AddCircle.equivIco (1 : ℝ) (0 : ℝ)) (q i) : ℝ)

theorem measurable_unitRepresentative : Measurable (unitRepresentative (n := n)) := by
  apply measurable_pi_lambda
  intro i
  exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIco (1 : ℝ) (0 : ℝ)).measurable.comp
    (measurable_pi_apply i))

private def reducedPoint (x : Symbol.Wavevector n) : Symbol.Wavevector n :=
  x - Floquet.latticeVector 1 (Floquet.cellIndex 1 x)

theorem unitRepresentative_projection (x : Symbol.Wavevector n) :
    unitRepresentative (Smooth.cellProjection 1 x) = reducedPoint x := by
  funext i
  change ((AddCircle.equivIco (1:ℝ) 0) (((x i / 1 : ℝ) : UnitAddCircle)) : ℝ)
    = x i - 1 * (⌊x i / 1⌋ : ℝ)
  rw [AddCircle.coe_equivIco_mk_apply]
  simp only [div_one,mul_one,one_mul]
  rfl

/-- Measurable phase on the half-open coordinate representative of the torus. -/
def unitCellPhase (k : Symbol.Wavevector n) (q : Torus n) : ℂ :=
  Floquet.phase k (unitRepresentative q)

theorem measurable_unitCellPhase (k : Symbol.Wavevector n) : Measurable (unitCellPhase k) :=
  ((Smooth.contDiff_phase (n := 2) k).continuous.measurable).comp measurable_unitRepresentative

@[simp] theorem norm_unitCellPhase (k : Symbol.Wavevector n) (q : Torus n) :
    ‖unitCellPhase k q‖ = 1 := Floquet.norm_phase _ _

/-- Multiply by the phase in the fundamental cube and extend periodically. -/
def resetMask (k : Symbol.Wavevector n) (χ : Symbol.Wavevector n → ℂ)
    (x : Symbol.Wavevector n) : ℂ :=
  Floquet.phase k (reducedPoint x) * χ x

theorem resetMask_periodic (k : Symbol.Wavevector n) {χ : Symbol.Wavevector n → ℂ}
    (hp : Floquet.Periodic 1 χ) : Floquet.Periodic 1 (resetMask k χ) := by
  intro m x
  have he := Floquet.cellIndex_sub one_ne_zero (x + Floquet.latticeVector 1 m) m
  rw [add_sub_cancel_right] at he
  have hf : Floquet.cellIndex 1 (x + Floquet.latticeVector 1 m) =
      Floquet.cellIndex 1 x + m := by
    rw [he]
    exact (sub_add_cancel _ _).symm
  have hr : reducedPoint (x + Floquet.latticeVector 1 m) = reducedPoint x := by
    unfold reducedPoint
    rw [hf,Floquet.latticeVector_add]
    abel
  unfold resetMask
  rw [hr,hp m x]

private theorem eventually_cellIndex_eq {x : Symbol.Wavevector n}
    (hx : ∀ i, x i ≠ (Floquet.cellIndex 1 x i : ℝ)) :
    ∀ᶠ y in 𝓝 x, Floquet.cellIndex 1 y = Floquet.cellIndex 1 x := by
  let U : Set (Symbol.Wavevector n) := ⋂ i : Fin n,
    (fun y : Symbol.Wavevector n => y i) ⁻¹'
      Ioo (Floquet.cellIndex 1 x i : ℝ) ((Floquet.cellIndex 1 x i : ℝ)+1)
  have hU : IsOpen U :=
    isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  have hxU : x ∈ U := by
    apply mem_iInter.2
    intro i
    have hlo : (Floquet.cellIndex 1 x i : ℝ) ≤ x i := by
      simpa [Floquet.cellIndex] using Int.floor_le (x i)
    have hhi : x i < (Floquet.cellIndex 1 x i : ℝ)+1 := by
      simp [Floquet.cellIndex, Int.lt_floor_add_one]
    exact ⟨hlo.lt_of_ne (Ne.symm (hx i)),hhi⟩
  filter_upwards [hU.mem_nhds hxU] with y hy
  funext i
  have hi : y i ∈ Ioo (Floquet.cellIndex 1 x i : ℝ) ((Floquet.cellIndex 1 x i : ℝ)+1) :=
    mem_iInter.1 hy i
  change ⌊y i / 1⌋ = Floquet.cellIndex 1 x i
  rw [div_one]
  exact Int.floor_eq_iff.2 ⟨hi.1.le,hi.2⟩

private theorem resetMask_eventually_gauge (k : Symbol.Wavevector n)
    (χ : Symbol.Wavevector n → ℂ) {x : Symbol.Wavevector n}
    (hx : ∀ i, x i ≠ (Floquet.cellIndex 1 x i : ℝ)) :
    resetMask k χ =ᶠ[𝓝 x] fun y =>
      Floquet.phase k (-Floquet.latticeVector 1 (Floquet.cellIndex 1 x)) * Floquet.gauge k χ y := by
  filter_upwards [eventually_cellIndex_eq hx] with y hy
  unfold resetMask reducedPoint Floquet.gauge
  rw [hy,sub_eq_add_neg,Floquet.phase_add]
  ring

private theorem chi_eventually_zero_of_face {χ : Symbol.Wavevector n → ℂ} {r : ℝ}
    (hr : 0 < r) (hc : ∀ x i (m : ℤ), |x i - (m : ℝ)| < r → χ x = 0)
    {x : Symbol.Wavevector n} (i : Fin n) (m : ℤ) (hx : x i = (m : ℝ)) :
    χ =ᶠ[𝓝 x] fun _ => 0 := by
  let U := (fun y : Symbol.Wavevector n => |y i - (m : ℝ)|) ⁻¹' Iio r
  have hU : IsOpen U := isOpen_Iio.preimage (((continuous_apply i).sub continuous_const).abs)
  have hxU : x ∈ U := by
    change |x i - (m : ℝ)| < r
    simpa only [hx,sub_self,abs_zero] using hr
  filter_upwards [hU.mem_nhds hxU] with y hy
  exact hc y i m hy

theorem resetMask_smooth (k : Symbol.Wavevector n) {χ : Symbol.Wavevector n → ℂ}
    {r : ℝ} (hr : 0 < r) (hχ : ContDiff ℝ 2 χ)
    (hc : ∀ x i (m : ℤ), |x i - (m : ℝ)| < r → χ x = 0) :
    ContDiff ℝ 2 (resetMask k χ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ∀ i, x i ≠ (Floquet.cellIndex 1 x i : ℝ)
  · have hs : ContDiff ℝ 2 (fun y =>
      Floquet.phase k (-Floquet.latticeVector 1 (Floquet.cellIndex 1 x)) *
      Floquet.gauge k χ y) := contDiff_const.mul ((Smooth.contDiff_phase (n := 2) k).mul hχ)
    exact hs.contDiffAt.congr_of_eventuallyEq (resetMask_eventually_gauge k χ hx)
  · push_neg at hx
    obtain ⟨i,hi⟩ := hx
    apply (contDiff_const (c := (0 : ℂ))).contDiffAt.congr_of_eventuallyEq
    filter_upwards [chi_eventually_zero_of_face hr hc i _ hi] with y hy
    simp [resetMask,hy]

/-- The gauge derivative includes exactly the Bloch momentum contribution.
This identity remains valid on the faces because both cutoffs vanish locally. -/
theorem partialD_resetMask (k : Symbol.Wavevector n) {χ : Symbol.Wavevector n → ℂ}
    {r : ℝ} (hr : 0 < r) (hχ : ContDiff ℝ 2 χ)
    (hc : ∀ x i (m : ℤ), |x i - (m : ℝ)| < r → χ x = 0)
    (j : Fin n) (x : Symbol.Wavevector n) :
    Floquet.partialD j (resetMask k χ) x =
      Floquet.phase k (reducedPoint x) * Floquet.covD k j χ x := by
  by_cases hx : ∀ i, x i ≠ (Floquet.cellIndex 1 x i : ℝ)
  · let a := Floquet.phase k (-Floquet.latticeVector 1 (Floquet.cellIndex 1 x))
    have hev := resetMask_eventually_gauge k χ hx
    change resetMask k χ =ᶠ[𝓝 x] fun y => a * Floquet.gauge k χ y at hev
    have hdiff : Differentiable ℝ (Floquet.gauge k χ) :=
      ((Smooth.contDiff_phase (n := 2) k).mul hχ).differentiable (by norm_num)
    unfold Floquet.partialD
    rw [hev.fderiv_eq, fderiv_const_mul (hdiff x), ContinuousLinearMap.smul_apply, smul_eq_mul]
    change a * Floquet.partialD j (Floquet.gauge k χ) x = _
    rw [Floquet.partialD_gauge k j (hχ.differentiable (by norm_num))]
    unfold reducedPoint Floquet.gauge
    rw [sub_eq_add_neg,Floquet.phase_add]
    dsimp only [a]
    ring
  · push_neg at hx
    obtain ⟨i,hi⟩ := hx
    have hev := chi_eventually_zero_of_face hr hc i _ hi
    have hreset : resetMask k χ =ᶠ[𝓝 x] fun _ => 0 := hev.mono fun y hy => by simp [resetMask,hy]
    have hzero : χ x = 0 := hev.self_of_nhds
    have hdχ : Floquet.partialD j χ x = 0 := by
      unfold Floquet.partialD
      rw [hev.fderiv_eq]
      simp
    have hdr : Floquet.partialD j (resetMask k χ) x = 0 := by
      unfold Floquet.partialD
      rw [hreset.fderiv_eq]
      simp
    rw [hdr]
    simp [Floquet.covD,hdχ,hzero]


/-- The change from momentum \(k\) to zero cancels the phase-gradient part
of the reset multiplier. Only the original cutoff derivative remains. -/
theorem covD_resetMask_cancel (k : Symbol.Wavevector n) {χ : Symbol.Wavevector n → ℂ}
    {r : ℝ} (hr : 0 < r) (hχ : ContDiff ℝ 2 χ)
    (hc : ∀ x i (m : ℤ), |x i - (m : ℝ)| < r → χ x = 0)
    (j : Fin n) (x : Symbol.Wavevector n) :
    Floquet.covD (-k) j (resetMask k χ) x =
      Floquet.phase k (reducedPoint x) * Floquet.partialD j χ x := by
  unfold Floquet.covD
  rw [partialD_resetMask k hr hχ hc]
  simp only [Floquet.covD, resetMask, Pi.neg_apply, Complex.ofReal_neg]
  ring

/-- The descended reset mask equals multiplication by the measurable unit
phase times the original descended cutoff. -/
theorem descend_resetMask (k : Symbol.Wavevector n) {χ : Symbol.Wavevector n → ℂ}
    {r : ℝ} (hr : 0 < r) (hχ : ContDiff ℝ 2 χ) (hp : Floquet.Periodic 1 χ)
    (hc : ∀ x i (m : ℤ), |x i - (m : ℝ)| < r → χ x = 0) (q : Torus n) :
    Smooth.descendCell one_ne_zero (resetMask_periodic k hp)
      (resetMask_smooth k hr hχ hc).continuous q =
      unitCellPhase k q * Smooth.descendCell one_ne_zero hp hχ.continuous q := by
  obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective (d := n) (show (1:ℝ) ≠ 0 from one_ne_zero) q
  rw [Smooth.descendCell_projection,Smooth.descendCell_projection]
  simp [resetMask,unitCellPhase,unitRepresentative_projection]


/-- The descended derivative commutator gains exactly the same pointwise
unit phase as the descended interior multiplier. -/
theorem descend_covD_resetMask (k : Symbol.Wavevector n) {χ : Symbol.Wavevector n → ℂ}
    {r : ℝ} (hr : 0 < r) (hχ : ContDiff ℝ 2 χ) (hp : Floquet.Periodic 1 χ)
    (hc : ∀ x i (m : ℤ), |x i - (m : ℝ)| < r → χ x = 0) (j : Fin n) (q : Torus n) :
    Smooth.descendCell one_ne_zero ((resetMask_periodic k hp).covD (-k) j)
      (Smooth.contDiff_covD (-k) j (resetMask_smooth k hr hχ hc)).continuous q =
      unitCellPhase k q * Smooth.descendCell one_ne_zero (hp.partialD j)
        (Smooth.contDiff_partialD j hχ).continuous q := by
  obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective (d := n) (show (1:ℝ) ≠ 0 from one_ne_zero) q
  rw [Smooth.descendCell_projection,Smooth.descendCell_projection,covD_resetMask_cancel k hr hχ hc]
  simp [unitCellPhase,unitRepresentative_projection]

end MaxwellND.Cell
