import Maxwell.CellPhaseCutoff

/-! # The compact lift of an interior periodic cutoff -/

noncomputable section
namespace Maxwell.Fiber

open Set Filter MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction

local instance cellInteriorCutoffMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

set_option maxHeartbeats 800000

/-- Restriction to one geometric cell, then extension by zero. -/
def cellInteriorLift (T : ℝ) (χ : Bloch.Space →ᵇ ℝ) : Bloch.ScalarField := by
  classical
  exact (openCell T).indicator (fun x => (χ x : ℂ))

theorem isOpen_openCell (T : ℝ) : IsOpen (openCell T) := by
  have he : openCell T = ⋂ i : Axis, (fun x : Bloch.Space => x i) ⁻¹' Ioo (0 : ℝ) T := by
    ext x
    simp [openCell]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

private theorem cellInteriorLift_tsupport_bounded {T r : ℝ} (_hr : 0 < r)
    (χ : Bloch.Space →ᵇ ℝ)
    (hface : ∀ (x : Bloch.Space) (i : Axis) (n : ℤ), |x i - T * (n : ℝ)| < r → χ x = 0) :
    tsupport (cellInteriorLift T χ) ⊆ Icc (fun _ => r) (fun _ => T - r) := by
  classical
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hn : cellInteriorLift T χ x ≠ 0 := Function.mem_support.mp hx
  have hx' : x ∈ openCell T := by
    by_contra h
    exact hn (by simp [cellInteriorLift, h])
  have hz (h : χ x = 0) : False := hn (by simp [cellInteriorLift, hx', h])
  constructor
  · intro i
    apply le_of_not_gt
    intro hi
    apply hz (hface x i 0 ?_)
    simpa only [Int.cast_zero, mul_zero, sub_zero, abs_of_pos (hx' i).1] using hi
  · intro i
    apply le_of_not_gt
    intro hi
    apply hz (hface x i 1 ?_)
    simp only [Int.cast_one, mul_one, abs_of_neg (sub_neg.mpr (hx' i).2)]
    linarith

theorem cellInteriorLift_tsupport_inside {T r : ℝ} (hr : 0 < r)
    (χ : Bloch.Space →ᵇ ℝ)
    (hface : ∀ (x : Bloch.Space) (i : Axis) (n : ℤ), |x i - T * (n : ℝ)| < r → χ x = 0) :
    tsupport (cellInteriorLift T χ) ⊆ openCell T := by
  intro x hx i
  have hk := cellInteriorLift_tsupport_bounded hr χ hface hx
  exact ⟨hr.trans_le (hk.1 i), (hk.2 i).trans_lt (sub_lt_self _ hr)⟩

theorem cellInteriorLift_compactSupport {T r : ℝ} (hr : 0 < r)
    (χ : Bloch.Space →ᵇ ℝ)
    (hface : ∀ (x : Bloch.Space) (i : Axis) (n : ℤ), |x i - T * (n : ℝ)| < r → χ x = 0) :
    HasCompactSupport (cellInteriorLift T χ) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (cellInteriorLift_tsupport_bounded hr χ hface)

theorem cellInteriorLift_smooth {T r : ℝ} (hr : 0 < r)
    (χ : Bloch.Space →ᵇ ℝ)
    (hχ : ContDiff ℝ 2 (fun x => (χ x : ℂ)))
    (hface : ∀ (x : Bloch.Space) (i : Axis) (n : ℤ), |x i - T * (n : ℝ)| < r → χ x = 0) :
    ContDiff ℝ 2 (cellInteriorLift T χ) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x ∈ openCell T
  · apply hχ.contDiffAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_openCell T).mem_nhds h] with y hy
    simp [cellInteriorLift, hy]
  · have hOut : x ∉ tsupport (cellInteriorLift T χ) := fun e =>
      h (cellInteriorLift_tsupport_inside hr χ hface e)
    apply (contDiff_const (c := (0 : ℂ))).contDiffAt.congr_of_eventuallyEq
    filter_upwards [(isClosed_closure (s := Function.support (cellInteriorLift T χ))).isOpen_compl.mem_nhds hOut]
      with y hy
    exact image_eq_zero_of_notMem_tsupport hy

/-- Periodizing the compact lift returns the given periodic cutoff. -/
theorem cellInteriorLift_periodize {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    (χ : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic T (fun x => (χ x : ℂ)))
    (hχ : ContDiff ℝ 2 (fun x => (χ x : ℂ)))
    (hface : ∀ (x : Bloch.Space) (i : Axis) (n : ℤ), |x i - T * (n : ℝ)| < r → χ x = 0) :
    (phasePeriodization hT 0 (cellInteriorLift T χ) (cellInteriorLift_smooth hr χ hχ hface).continuous
      (cellInteriorLift_compactSupport hr χ hface)).val = fun x => (χ x : ℂ) := by
  classical
  funext x
  let n (i : Axis) : ℤ := ⌊x i / T⌋
  let y : Bloch.Space := x - Bloch.latticeVector T n
  have hy₀ (i : Axis) : 0 ≤ y i := by
    change 0 ≤ x i - T * (n i : ℝ)
    have h := (le_div_iff₀ hT).mp (Int.floor_le (x i / T))
    linarith [show (n i : ℝ) * T ≤ x i from h]
  have hy₁ (i : Axis) : y i < T := by
    change x i - T * (n i : ℝ) < T
    have h := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x i / T))
    nlinarith [show x i < ((n i : ℝ) + 1) * T from h]
  have hzero (m : Lattice) (hm : m ≠ n) : cellInteriorLift T χ (x - Bloch.latticeVector T m) = 0 := by
    have hOut : x - Bloch.latticeVector T m ∉ openCell T := by
      intro h
      apply hm
      funext i
      symm
      apply Int.floor_eq_iff.mpr
      have h' : 0 < x i - T * (m i : ℝ) ∧ x i - T * (m i : ℝ) < T := h i
      exact ⟨(le_div_iff₀ hT).mpr (by linarith [h'.1]),
        (div_lt_iff₀ hT).mpr (by nlinarith [h'.2])⟩
    simp [cellInteriorLift, hOut]
  have hz (z : Bloch.Space) : Bloch.phase (0 : Wave) z = 1 := by
    simp [Bloch.phase, Bloch.exponent_apply]
  change (∑' m : Lattice, Bloch.phase 0 (Bloch.latticeVector T m) *
    Bloch.gauge 0 (cellInteriorLift T χ) (x - Bloch.latticeVector T m)) = (χ x : ℂ)
  simp only [hz, one_mul, Bloch.gauge]
  rw [tsum_eq_single n hzero]
  change cellInteriorLift T χ y = (χ x : ℂ)
  have hp' : (χ x : ℂ) = (χ y : ℂ) := by
    have h := hp n y
    change (χ (y + Bloch.latticeVector T n) : ℂ) = (χ y : ℂ) at h
    simpa only [y, sub_add_cancel] using h
  by_cases hy : y ∈ openCell T
  · simp [cellInteriorLift, hy, hp']
  · rw [hp']
    have hN : ∃ i : Axis, y i = 0 := by
      by_contra! hn
      exact hy (fun i => ⟨(hy₀ i).lt_of_ne' (hn i), hy₁ i⟩)
    obtain ⟨i, hi⟩ := hN
    have hh := hface y i 0 (by simpa only [hi, Int.cast_zero, mul_zero, sub_zero, abs_zero] using hr)
    simp [cellInteriorLift, hy, hh]

/-- The phase-reset multiplier of a periodic cutoff vanishing near all faces. -/
def interiorPhaseMul {T r : ℝ} (hT : 0 < T) (hr : 0 < r) (χ : Bloch.Space →ᵇ ℝ)
    (hχ : ContDiff ℝ 2 (fun x => (χ x : ℂ)))
    (hface : ∀ (x : Bloch.Space) (i : Axis) (n : ℤ), |x i - T * (n : ℝ)| < r → χ x = 0)
    (k : Wave) : CellL2 →L[ℂ] CellL2 :=
  (phasePeriodization hT k (cellInteriorLift T χ) (cellInteriorLift_smooth hr χ hχ hface).continuous
    (cellInteriorLift_compactSupport hr χ hface)).mulCell hT.ne'

/-- The phase-reset cross correction of such a cutoff. -/
def interiorPhaseError {T r : ℝ} (hT : 0 < T) (hr : 0 < r) (χ : Bloch.Space →ᵇ ℝ)
    (hχ : ContDiff ℝ 2 (fun x => (χ x : ℂ)))
    (hface : ∀ (x : Bloch.Space) (i : Axis) (n : ℤ), |x i - T * (n : ℝ)| < r → χ x = 0)
    (k : Wave) : CellL2 →L[ℂ] CellL2 :=
  scalarCutoffError hT.ne' (phaseDerivative hT k (cellInteriorLift_smooth hr χ hχ hface)
    (cellInteriorLift_compactSupport hr χ hface))

theorem interiorPhaseMul_zero {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    (χ : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic T (fun x => (χ x : ℂ)))
    (hχ : ContDiff ℝ 2 (fun x => (χ x : ℂ)))
    (hface : ∀ (x : Bloch.Space) (i : Axis) (n : ℤ), |x i - T * (n : ℝ)| < r → χ x = 0) :
    interiorPhaseMul hT hr χ hχ hface 0 = cellMaterial hT.ne' χ hp := by
  apply ContinuousLinearMap.ext
  intro u
  apply cellFourier.injective
  apply Lp.ext
  let P := phasePeriodization hT 0 (cellInteriorLift T χ) (cellInteriorLift_smooth hr χ hχ hface).continuous
    (cellInteriorLift_compactSupport hr χ hface)
  filter_upwards [P.mulCell_ae hT.ne' u, cellMaterial_ae hT.ne' χ hp u] with q hP hC
  change cellFourier (P.mulCell hT.ne' u) q = cellFourier (cellMaterial hT.ne' χ hp u) q
  rw [hP, hC]
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT.ne' q
  simp only [descendCell_projection, materialOnTorus_projection]
  rw [show P.val x = (χ x : ℂ) from congrFun (cellInteriorLift_periodize hT hr χ hp hχ hface) x]

theorem interiorPhaseError_zero {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    (χ : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic T (fun x => (χ x : ℂ)))
    (hχ : ContDiff ℝ 2 (fun x => (χ x : ℂ)))
    (hface : ∀ (x : Bloch.Space) (i : Axis) (n : ℤ), |x i - T * (n : ℝ)| < r → χ x = 0)
    (dχ : Axis → Bloch.Space →ᵇ ℝ)
    (hdp : ∀ j, Bloch.Periodic T (fun x => (dχ j x : ℂ)))
    (hd : ∀ j x, (dχ j x : ℂ) = Bloch.partialD j (fun y => (χ y : ℂ)) x) :
    interiorPhaseError hT hr χ hχ hface 0 = cellCutoffError hT.ne' dχ hdp := by
  apply ContinuousLinearMap.ext
  intro u
  apply cellFourier.injective
  apply Lp.ext
  let D := phaseDerivative hT 0 (cellInteriorLift_smooth hr χ hχ hface)
    (cellInteriorLift_compactSupport hr χ hface)
  filter_upwards [scalarCutoffError_ae hT.ne' D u, cellCutoffError_ae hT.ne' dχ hdp u] with q hD hC
  change cellFourier (scalarCutoffError hT.ne' D u) q = cellFourier (cellCutoffError hT.ne' dχ hdp u) q
  rw [hD, hC]
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT.ne' q
  apply Finset.sum_congr rfl
  intro j _
  simp only [descendCell_projection, materialOnTorus_projection]
  have hVal := phaseDerivative_zero_val hT (cellInteriorLift_smooth hr χ hχ hface)
    (cellInteriorLift_compactSupport hr χ hface) j
  rw [cellInteriorLift_periodize hT hr χ hp hχ hface] at hVal
  rw [show (D j).val x = _ from congrFun hVal x, hd j x]

/-- The phase-reset localizer maps the weak Bloch graph to momentum zero and
preserves the ordinary localized field and full residual norms. -/
theorem CellCurl.interior_phase_cutoff {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    (χ : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic T (fun x => (χ x : ℂ)))
    (hχ : ContDiff ℝ 2 (fun x => (χ x : ℂ)))
    (hface : ∀ (x : Bloch.Space) (i : Axis) (n : ℤ), |x i - T * (n : ℝ)| < r → χ x = 0)
    (dχ : Axis → Bloch.Space →ᵇ ℝ)
    (hdp : ∀ j, Bloch.Periodic T (fun x => (dχ j x : ℂ)))
    (hd : ∀ j x, (dχ j x : ℂ) = Bloch.partialD j (fun y => (χ y : ℂ)) x)
    {k : Wave} {u c : CellL2} (h : CellCurl (2 * Real.pi / T) k u c) :
    let M := interiorPhaseMul hT hr χ hχ hface k
    let R := interiorPhaseError hT hr χ hχ hface k
    CellCurl (2 * Real.pi / T) 0 (M u) (M c + R u) ∧
    ‖M u‖ = ‖cellMaterial hT.ne' χ hp u‖ ∧
    ∀ (v w : CellL2), ‖M v + R w‖ =
      ‖cellMaterial hT.ne' χ hp v + cellCutoffError hT.ne' dχ hdp w‖ := by
  let hf := cellInteriorLift_smooth hr χ hχ hface
  let hc := cellInteriorLift_compactSupport hr χ hface
  have hs := cellInteriorLift_tsupport_inside hr χ hface
  refine ⟨h.phase_cutoff hT k hf hc, ?_, fun v w => ?_⟩
  · have he := norm_phase_cutoff_field_eq hT k hf hc hs u
    change ‖interiorPhaseMul hT hr χ hχ hface k u‖ =
      ‖interiorPhaseMul hT hr χ hχ hface 0 u‖ at he
    simpa only [interiorPhaseMul_zero hT hr χ hp hχ hface] using he
  · have he := norm_phase_cutoff_residual_eq hT k hf hc hs w v
    change ‖interiorPhaseMul hT hr χ hχ hface k v + interiorPhaseError hT hr χ hχ hface k w‖ =
      ‖interiorPhaseMul hT hr χ hχ hface 0 v + interiorPhaseError hT hr χ hχ hface 0 w‖ at he
    simpa only [interiorPhaseMul_zero hT hr χ hp hχ hface,
      interiorPhaseError_zero hT hr χ hp hχ hface dχ hdp hd] using he

/-- The phase-reset cutoff switches between two materials that agree wherever
the original periodic cutoff is retained. -/
theorem interiorPhaseMul_intertwines {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    (χ : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic T (fun x => (χ x : ℂ)))
    (hχ : ContDiff ℝ 2 (fun x => (χ x : ℂ)))
    (hface : ∀ (x : Bloch.Space) (i : Axis) (n : ℤ), |x i - T * (n : ℝ)| < r → χ x = 0)
    (k : Wave) (A B : CellL2 →L[ℂ] CellL2) (a b : Bloch.BrillouinTorus → ℂ)
    (hA : ∀ u, ∀ᵐ q ∂volume, cellFourier (A u) q = a q • cellFourier u q)
    (hB : ∀ u, ∀ᵐ q ∂volume, cellFourier (B u) q = b q • cellFourier u q)
    (hm : ∀ᵐ q ∂volume, (a q - b q) * materialOnTorus hT.ne' χ hp q = 0)
    (u : CellL2) :
    interiorPhaseMul hT hr χ hχ hface k (A u) =
      B (interiorPhaseMul hT hr χ hχ hface k u) := by
  let hf := cellInteriorLift_smooth hr χ hχ hface
  let hc := cellInteriorLift_compactSupport hr χ hface
  have hs := cellInteriorLift_tsupport_inside hr χ hface
  apply phase_cutoff_intertwines_materials hT k hf hc hs A B a b hA hB _ u
  filter_upwards [hm] with q hq
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT.ne' q
  rw [descendCell_projection]
  rw [show (phasePeriodization hT 0 (cellInteriorLift T χ) hf.continuous hc).val x =
    (χ x : ℂ) from congrFun (cellInteriorLift_periodize hT hr χ hp hχ hface) x]
  simpa only [materialOnTorus_projection] using hq

/-- An interior cutoff gives a periodic pair with the same localized norms.
Its defects are the cutoff of the original defects plus the derivative cross terms. -/
theorem interior_phase_cutoff_pair {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    (χ : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic T (fun x => (χ x : ℂ)))
    (hχ : ContDiff ℝ 2 (fun x => (χ x : ℂ)))
    (hface : ∀ (x : Bloch.Space) (i : Axis) (n : ℤ), |x i - T * (n : ℝ)| < r → χ x = 0)
    (dχ : Axis → Bloch.Space →ᵇ ℝ)
    (hdp : ∀ j, Bloch.Periodic T (fun x => (dχ j x : ℂ)))
    (hd : ∀ j x, (dχ j x : ℂ) = Bloch.partialD j (fun y => (χ y : ℂ)) x)
    (k : Wave) (A B : CellL2 →L[ℂ] CellL2) {z : ℂ}
    (hm : ∀ u, interiorPhaseMul hT hr χ hχ hface k (A u) =
      B (interiorPhaseMul hT hr χ hχ hface k u))
    {H E f g : CellL2} (hH : CellCurl (2 * Real.pi / T) k H (A E + f))
    (hE : CellCurl (2 * Real.pi / T) k E (z • H + g)) :
    let M := interiorPhaseMul hT hr χ hχ hface k
    let R := interiorPhaseError hT hr χ hχ hface k
    let M₀ := cellMaterial hT.ne' χ hp
    let R₀ := cellCutoffError hT.ne' dχ hdp
    CellCurl (2 * Real.pi / T) 0 (M H) (B (M E) + (M f + R H)) ∧
    CellCurl (2 * Real.pi / T) 0 (M E) (z • M H + (M g + R E)) ∧
    ‖M H‖ = ‖M₀ H‖ ∧ ‖M E‖ = ‖M₀ E‖ ∧
    ‖M f + R H‖ = ‖M₀ f + R₀ H‖ ∧ ‖M g + R E‖ = ‖M₀ g + R₀ E‖ := by
  have hG := phase_cutoff_pair hT k (cellInteriorLift_smooth hr χ hχ hface)
    (cellInteriorLift_compactSupport hr χ hface) A B hm hH hE
  have hNh := hH.interior_phase_cutoff hT hr χ hp hχ hface dχ hdp hd
  have hNe := hE.interior_phase_cutoff hT hr χ hp hχ hface dχ hdp hd
  exact ⟨hG.1, hG.2, hNh.2.1, hNe.2.1, hNh.2.2 f H, hNe.2.2 g E⟩

end Maxwell.Fiber
