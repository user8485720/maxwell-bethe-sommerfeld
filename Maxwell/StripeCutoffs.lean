import Maxwell.CollarSmoothing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Quantitative smooth periodic cutoffs near lattice faces -/

noncomputable section
namespace Maxwell.CollarSmoothing

open Filter Set
open scoped BoundedContinuousFunction ContDiff Topology

set_option maxHeartbeats 600000

private def faceEnergy (t : ℝ) : ℝ := Real.sin (Real.pi * t) ^ 2

private theorem faceEnergy_smooth : ContDiff ℝ ∞ faceEnergy := by
  unfold faceEnergy
  fun_prop

private theorem faceEnergy_periodic : Function.Periodic faceEnergy 1 := by
  intro t
  simp only [faceEnergy, mul_add, mul_one, Real.sin_add_pi, neg_sq]

private theorem faceEnergy_sub_int (t : ℝ) (k : ℤ) :
    faceEnergy (t - (k : ℝ)) = faceEnergy t := by
  simpa [sub_eq_add_neg, zsmul_eq_mul] using (faceEnergy_periodic.zsmul (-k)) t

private theorem faceEnergy_ge_dist_sq (t : ℝ) :
    ∃ k : ℤ, (2 * |t - (k : ℝ)|) ^ 2 ≤ faceEnergy t := by
  let k := ⌊t + 1/2⌋
  have hleft : (k : ℝ) ≤ t + 1/2 := Int.floor_le _
  have hright : t + 1/2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hd : |t - (k : ℝ)| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨k, ?_⟩
  rw [← faceEnergy_sub_int t k]
  let x := |t - (k : ℝ)|
  have hx : 0 ≤ x := abs_nonneg _
  have hs := Real.le_sin_mul (x := 2 * x) (by positivity) (by dsimp [x]; linarith)
  rw [show Real.pi / 2 * (2 * x) = Real.pi * x by ring] at hs
  have hsq := (sq_le_sq₀ (by positivity) ((show 0 ≤ 2 * x by positivity).trans hs)).2 hs
  have he (s : ℝ) : faceEnergy |s| = faceEnergy s := by
    rcases le_or_gt 0 s with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h]
      simp [faceEnergy]
  rw [← he]
  exact hsq

private theorem faceEnergy_le_dist_sq (t : ℝ) (k : ℤ) :
    faceEnergy t ≤ (Real.pi * |t - (k : ℝ)|) ^ 2 := by
  rw [← faceEnergy_sub_int t k]
  unfold faceEnergy
  rw [← sq_abs (Real.sin _)]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2
  simpa only [abs_mul, abs_of_pos Real.pi_pos] using
    (Real.abs_sin_le_abs (x := Real.pi * (t - (k : ℝ))))

private theorem transition_deriv_zero_of_lt {t : ℝ} (ht : t < 0) :
    deriv Real.smoothTransition t = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
    (gt_mem_nhds ht).mono fun s h => Real.smoothTransition.zero_of_nonpos (le_of_lt h)
  rw [he.deriv_eq, deriv_const]

private theorem transition_deriv_zero_of_gt {t : ℝ} (ht : 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
    (lt_mem_nhds ht).mono fun s h => Real.smoothTransition.one_of_one_le (le_of_lt h)
  rw [he.deriv_eq, deriv_const]

private theorem exists_transition_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  have hc : Continuous fun t => |deriv Real.smoothTransition t| :=
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by decide)).abs
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one : (Icc (0 : ℝ) 1).Nonempty) hc.continuousOn
  refine ⟨_, abs_nonneg (deriv Real.smoothTransition x), fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact hmax ht
  · rcases not_and_or.mp ht with h | h
    · rw [transition_deriv_zero_of_lt (lt_of_not_ge h), abs_zero]
      positivity
    · rw [transition_deriv_zero_of_gt (lt_of_not_ge h), abs_zero]
      positivity

private def transitionDerivBound : ℝ := Classical.choose exists_transition_deriv_bound

private theorem transitionDerivBound_nonneg : 0 ≤ transitionDerivBound :=
  (Classical.choose_spec exists_transition_deriv_bound).1

private theorem abs_deriv_transition_le (t : ℝ) :
    |deriv Real.smoothTransition t| ≤ transitionDerivBound :=
  (Classical.choose_spec exists_transition_deriv_bound).2 t

private def gateWidth (w : ℝ) : ℝ := w ^ 2 / 32

private def gateLevel (w : ℝ) (j : ℕ) : ℝ := ((j : ℝ) + 1) * gateWidth w

private theorem gateLevel_succ (w : ℝ) (j : ℕ) :
    gateLevel w (j+1) = gateLevel w j + gateWidth w := by
  simp [gateLevel, add_mul]

private theorem gateWidth_pos {w : ℝ} (hw : 0 < w) : 0 < gateWidth w := by
  unfold gateWidth
  positivity

private def gateArgument (w : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (faceEnergy t - gateLevel w j) / gateWidth w

private def faceGate (w : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (gateArgument w j t)

private theorem faceGate_smooth (w : ℝ) (j : ℕ) : ContDiff ℝ ∞ (faceGate w j) := by
  have hc : ContDiff ℝ ∞ (gateArgument w j) :=
    (faceEnergy_smooth.sub contDiff_const).div_const _
  exact Real.smoothTransition.contDiff.comp hc

private theorem faceGate_add_int (w : ℝ) (j : ℕ) (t : ℝ) (k : ℤ) :
    faceGate w j (t + (k : ℝ)) = faceGate w j t := by
  have h : faceEnergy (t + (k : ℝ)) = faceEnergy t := by
    simpa only [zsmul_eq_mul, mul_one] using (faceEnergy_periodic.zsmul k) t
  simp only [faceGate, gateArgument, h]

private theorem faceGate_zero {w : ℝ} (hw : 0 < w) {j : ℕ} {t : ℝ}
    (h : faceEnergy t ≤ gateLevel w j) : faceGate w j t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) (gateWidth_pos hw).le)

private theorem faceGate_one {w : ℝ} (hw : 0 < w) {j : ℕ} {t : ℝ}
    (h : gateLevel w (j+1) ≤ faceEnergy t) : faceGate w j t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (gateWidth_pos hw)).mpr
  rw [gateLevel_succ] at h
  dsimp [gateArgument]
  linarith

private theorem gateLevel_le_sq {w : ℝ} {j : ℕ} (hj : j ≤ 31) :
    gateLevel w j ≤ w ^ 2 := by
  have hj' : (j : ℝ) ≤ 31 := by exact_mod_cast hj
  unfold gateLevel gateWidth
  nlinarith only [mul_le_mul_of_nonneg_right hj' (sq_nonneg w)]

private theorem deriv_faceEnergy (t : ℝ) :
    deriv faceEnergy t = 2 * Real.sin (Real.pi * t) * (Real.cos (Real.pi * t) * Real.pi) := by
  have h := ((hasDerivAt_id t).const_mul Real.pi).sin.pow 2
  simpa only [faceEnergy, id_eq, Nat.cast_ofNat, mul_one, Nat.reduceSub, pow_one] using h.deriv

private theorem deriv_faceGate (w : ℝ) (j : ℕ) (t : ℝ) :
    deriv (faceGate w j) t =
      deriv Real.smoothTransition (gateArgument w j t) * (deriv faceEnergy t / gateWidth w) := by
  have hf := (faceEnergy_smooth.differentiable (by simp)).differentiableAt (x := t)
  have harg := (hf.hasDerivAt.sub_const (gateLevel w j)).div_const (gateWidth w)
  exact (((Real.smoothTransition.contDiff (n := 1)).differentiable (by decide)).differentiableAt.hasDerivAt.comp t harg).deriv

/-- One derivative bound works for the entire nested family. -/
def faceCutoffDerivativeConstant : ℝ := 64 * Real.pi * transitionDerivBound

theorem faceCutoffDerivativeConstant_nonneg : 0 ≤ faceCutoffDerivativeConstant := by
  unfold faceCutoffDerivativeConstant
  exact mul_nonneg (by positivity) transitionDerivBound_nonneg

private theorem abs_deriv_faceGate_le {w : ℝ} (hw : 0 < w) {j : ℕ} (hj : j + 1 ≤ 31)
    (t : ℝ) : |deriv (faceGate w j) t| ≤ faceCutoffDerivativeConstant / w := by
  rw [deriv_faceGate]
  by_cases h : faceEnergy t ≤ gateLevel w (j+1)
  · have hsin : |Real.sin (Real.pi * t)| ≤ w := by
      apply (sq_le_sq₀ (abs_nonneg _) hw.le).mp
      rw [sq_abs]
      exact h.trans (gateLevel_le_sq hj)
    have hder : |deriv faceEnergy t| ≤ 2 * w * Real.pi := by
      rw [deriv_faceEnergy, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_pos Real.pi_pos]
      calc
        _ ≤ (2 * w) * (1 * Real.pi) := by
          gcongr
          exact Real.abs_cos_le_one _
        _ = _ := by ring
    rw [abs_mul, abs_div, abs_of_pos (gateWidth_pos hw)]
    refine (mul_le_mul (abs_deriv_transition_le _) (div_le_div_of_nonneg_right hder (gateWidth_pos hw).le)
      (div_nonneg (abs_nonneg _) (gateWidth_pos hw).le) transitionDerivBound_nonneg).trans_eq ?_
    unfold faceCutoffDerivativeConstant gateWidth
    field_simp
    ring
  · have hgt : 1 < gateArgument w j t := by
      apply (lt_div_iff₀ (gateWidth_pos hw)).mpr
      have hh := lt_of_not_ge h
      rw [gateLevel_succ] at hh
      linarith
    rw [transition_deriv_zero_of_gt hgt, zero_mul, abs_zero]
    exact div_nonneg faceCutoffDerivativeConstant_nonneg hw.le

private theorem deriv_faceGate_zero_off_next {w : ℝ} (hw : 0 < w) {j : ℕ} {t : ℝ}
    (h : gateLevel w (j+1) < faceEnergy t) : deriv (faceGate w j) t = 0 := by
  have hgt : 1 < gateArgument w j t := by
    apply (lt_div_iff₀ (gateWidth_pos hw)).mpr
    rw [gateLevel_succ] at h
    dsimp [gateArgument]
    linarith
  rw [deriv_faceGate, transition_deriv_zero_of_gt hgt, zero_mul]

/-- A cutoff equal to one near the union of faces. Increasing the level makes
the support of this cutoff wider. -/
def nestedFaceCutoff (w : ℝ) (j : ℕ) (x : Space) : ℝ :=
  1 - ∏ i : Fin 3, faceGate w j (x i)

theorem nestedFaceCutoff_smooth (w : ℝ) (j : ℕ) : ContDiff ℝ ∞ (nestedFaceCutoff w j) :=
  contDiff_const.sub (contDiff_prod fun i _ => (faceGate_smooth w j).comp (contDiff_apply ℝ ℝ i))

theorem nestedFaceCutoff_periodic (w : ℝ) (j : ℕ) :
    InvariantUnder latticeTranslate (nestedFaceCutoff w j) := by
  intro m x
  simp only [nestedFaceCutoff, latticeTranslate, faceGate_add_int]

theorem nestedFaceCutoff_bounds (w : ℝ) (j : ℕ) (x : Space) :
    nestedFaceCutoff w j x ∈ Icc (0 : ℝ) 1 := by
  have hg₀ (i : Fin 3) : 0 ≤ faceGate w j (x i) := Real.smoothTransition.nonneg _
  have hg₁ (i : Fin 3) : faceGate w j (x i) ≤ 1 := Real.smoothTransition.le_one _
  exact ⟨sub_nonneg.mpr (Finset.prod_le_one (fun i _ => hg₀ i) (fun i _ => hg₁ i)),
    sub_le_self _ (Finset.prod_nonneg fun i _ => hg₀ i)⟩

private theorem nestedFaceCutoff_eq_one {w : ℝ} (hw : 0 < w) {j : ℕ} {x : Space}
    (h : ∃ i : Fin 3, faceEnergy (x i) ≤ gateLevel w j) : nestedFaceCutoff w j x = 1 := by
  obtain ⟨i, hi⟩ := h
  rw [nestedFaceCutoff, Finset.prod_eq_zero (Finset.mem_univ i) (faceGate_zero hw hi), sub_zero]

/-- The initial cutoff is identically one on a strictly positive face collar. -/
theorem nestedFaceCutoff_eq_one_on_inner {w : ℝ} (hw : 0 < w) {x : Space}
    (hx : x ∈ stripe (w / (8 * Real.pi))) : nestedFaceCutoff w 0 x = 1 := by
  obtain ⟨i, k, hk⟩ := hx
  apply nestedFaceCutoff_eq_one hw
  refine ⟨i, (faceEnergy_le_dist_sq _ k).trans ?_⟩
  have hπ : 0 < Real.pi := Real.pi_pos
  have ht : Real.pi * |x i - (k : ℝ)| ≤ w / 8 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 8 * Real.pi)).mp hk
    linarith
  have hs := pow_le_pow_left₀ (mul_nonneg hπ.le (abs_nonneg _)) ht 2
  exact hs.trans (by simp [gateLevel, gateWidth]; nlinarith [sq_nonneg w])

theorem nestedFaceCutoff_eq_zero_off {w : ℝ} (hw : 0 < w) {j : ℕ} (hj : j+1 ≤ 31)
    {x : Space} (hx : x ∉ stripe w) : nestedFaceCutoff w j x = 0 := by
  have h (i : Fin 3) : faceGate w j (x i) = 1 := by
    apply faceGate_one hw
    obtain ⟨k, hk⟩ := faceEnergy_ge_dist_sq (x i)
    have hd : w ≤ |x i - (k : ℝ)| := le_of_not_gt fun h => hx ⟨i, k, h⟩
    exact (gateLevel_le_sq hj).trans ((pow_le_pow_left₀ hw.le (by linarith) 2).trans hk)
  simp [nestedFaceCutoff, h]

/-- Wherever a cutoff is nonzero, the next cutoff equals one. -/
theorem nestedFaceCutoff_next_eq_one {w : ℝ} (hw : 0 < w) {j : ℕ} {x : Space}
    (h : nestedFaceCutoff w j x ≠ 0) : nestedFaceCutoff w (j+1) x = 1 := by
  apply nestedFaceCutoff_eq_one hw
  by_contra! hn
  apply h
  have he (i : Fin 3) : faceGate w j (x i) = 1 := faceGate_one hw (hn i).le
  simp [nestedFaceCutoff, he]

private def faceCutoffD (w : ℝ) (j : ℕ) (i : Fin 3) (x : Space) : ℝ :=
  fderiv ℝ (nestedFaceCutoff w j) x (Bloch.axisVector i)

private theorem faceCutoffD_formula (w : ℝ) (j : ℕ) (i : Fin 3) (x : Space) :
    faceCutoffD w j i x =
      -(∏ l ∈ (Finset.univ : Finset (Fin 3)).erase i, faceGate w j (x l)) *
        deriv (faceGate w j) (x i) := by
  classical
  let f (l : Fin 3) (y : Space) := faceGate w j (y l)
  have hF (l : Fin 3) : ContDiff ℝ ∞ (f l) :=
    (faceGate_smooth w j).comp (contDiff_apply ℝ ℝ l)
  change (fderiv ℝ (fun y : Space => 1 - ∏ l, f l y) x) (Bloch.axisVector i) = _
  rw [fderiv_const_sub (1 : ℝ)]
  change (-fderiv ℝ (∏ l : Fin 3, f l ·) x) (Bloch.axisVector i) = _
  rw [fderiv_finset_prod (fun l _ => ((hF l).differentiable (by simp)).differentiableAt)]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, neg_mul]
  congr 1
  have h (l : Fin 3) : fderiv ℝ (f l) x (Bloch.axisVector i) =
      deriv (faceGate w j) (x l) * (Bloch.axisVector i l) := by
    have hG := ((faceGate_smooth w j).differentiable (by simp)).differentiableAt (x := x l)
    have hG' : HasDerivAt (faceGate w j) (deriv (faceGate w j) (x l)) (x l) := hG.hasDerivAt
    have hproj : HasFDerivAt (𝕜 := ℝ) (fun y : Space => y l)
        (ContinuousLinearMap.proj l) x := hasFDerivAt_apply l x
    have hh := hG'.comp_hasFDerivAt_of_eq x hproj rfl
    exact congrArg (fun L : Space →L[ℝ] ℝ => L (Bloch.axisVector i)) hh.fderiv
  simp_rw [h]
  rw [Finset.sum_eq_single i]
  · simp [Bloch.axisVector, f]
  · intro l _ hl
    have hz : Bloch.axisVector i l = 0 := Pi.single_eq_of_ne hl _
    rw [hz, mul_zero, mul_zero]
  · simp

private theorem abs_faceCutoffD_le {w : ℝ} (hw : 0 < w) {j : ℕ} (hj : j+1 ≤ 31)
    (i : Fin 3) (x : Space) :
    |faceCutoffD w j i x| ≤ faceCutoffDerivativeConstant / w *
      |nestedFaceCutoff w (j+1) x| := by
  rw [faceCutoffD_formula]
  by_cases h : faceEnergy (x i) ≤ gateLevel w (j+1)
  · rw [nestedFaceCutoff_eq_one hw ⟨i, h⟩, abs_one, mul_one, abs_mul, abs_neg]
    have hp (l : Fin 3) : 0 ≤ faceGate w j (x l) := Real.smoothTransition.nonneg _
    have h₁ : (∏ l ∈ (Finset.univ : Finset (Fin 3)).erase i, faceGate w j (x l)) ≤ 1 :=
      Finset.prod_le_one (fun l _ => hp l) (fun l _ => Real.smoothTransition.le_one _)
    rw [abs_of_nonneg (Finset.prod_nonneg fun l _ => hp l)]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans (abs_deriv_faceGate_le hw hj _)
  · rw [deriv_faceGate_zero_off_next hw (lt_of_not_ge h), mul_zero, abs_zero]
    exact mul_nonneg (div_nonneg faceCutoffDerivativeConstant_nonneg hw.le) (abs_nonneg _)

/-- Bounded continuous representative of a member of the cutoff family. -/
def nestedFaceCutoffBCF (w : ℝ) (j : ℕ) : Space →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (nestedFaceCutoff w j)
    (nestedFaceCutoff_smooth w j).continuous 1 (fun x => by
      have h := nestedFaceCutoff_bounds w j x
      rw [Real.norm_of_nonneg h.1]
      exact h.2)

@[simp] theorem nestedFaceCutoffBCF_apply (w : ℝ) (j : ℕ) (x : Space) :
    nestedFaceCutoffBCF w j x = nestedFaceCutoff w j x := rfl

theorem nestedFaceCutoffBCF_periodic (w : ℝ) (j : ℕ) :
    Bloch.Periodic 1 (fun x => (nestedFaceCutoffBCF w j x : ℂ)) :=
  blochPeriodic_of_invariant (nestedFaceCutoff_periodic w j)

theorem nestedFaceCutoffBCF_smooth (w : ℝ) (j : ℕ) :
    ContDiff ℝ 2 (fun x => (nestedFaceCutoffBCF w j x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp ((nestedFaceCutoff_smooth w j).of_le (WithTop.coe_le_coe.mpr le_top))

/-- Bounded continuous representatives of the coordinate derivatives. -/
def nestedFaceCutoffDerivative {w : ℝ} (hw : 0 < w) {j : ℕ} (hj : j+1 ≤ 31)
    (i : Fin 3) : Space →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (faceCutoffD w j i)
    (((nestedFaceCutoff_smooth w j).continuous_fderiv (by simp)).clm_apply continuous_const)
    (faceCutoffDerivativeConstant / w) (fun x => by
      rw [Real.norm_eq_abs]
      apply (abs_faceCutoffD_le hw hj i x).trans
      rw [abs_of_nonneg (nestedFaceCutoff_bounds w (j+1) x).1]
      exact mul_le_of_le_one_right (div_nonneg faceCutoffDerivativeConstant_nonneg hw.le)
        (nestedFaceCutoff_bounds w (j+1) x).2)

theorem nestedFaceCutoffDerivative_eq {w : ℝ} (hw : 0 < w) {j : ℕ} (hj : j+1 ≤ 31)
    (i : Fin 3) (x : Space) :
    (nestedFaceCutoffDerivative hw hj i x : ℂ) =
      Bloch.partialD i (fun y => (nestedFaceCutoffBCF w j y : ℂ)) x := by
  unfold Bloch.partialD
  have h := Complex.ofRealCLM.hasFDerivAt.comp x
    (((nestedFaceCutoff_smooth w j).differentiable (by simp)).differentiableAt.hasFDerivAt)
  rw [show fderiv ℝ (fun y => (nestedFaceCutoffBCF w j y : ℂ)) x = _ from h.fderiv]
  rfl

theorem nestedFaceCutoffDerivative_periodic {w : ℝ} (hw : 0 < w) {j : ℕ} (hj : j+1 ≤ 31)
    (i : Fin 3) : Bloch.Periodic 1 (fun x => (nestedFaceCutoffDerivative hw hj i x : ℂ)) := by
  simp_rw [nestedFaceCutoffDerivative_eq]
  exact (nestedFaceCutoffBCF_periodic w j).partialD i

theorem nestedFaceCutoffDerivative_localized {w : ℝ} (hw : 0 < w) {j : ℕ} (hj : j+1 ≤ 31)
    (i : Fin 3) (x : Space) :
    |nestedFaceCutoffDerivative hw hj i x| ≤
      faceCutoffDerivativeConstant / w * |nestedFaceCutoffBCF w (j+1) x| :=
  abs_faceCutoffD_le hw hj i x

/-- The interior cutoff removes the smallest member of the nested family. -/
def cellInteriorCutoff (w : ℝ) : Space →ᵇ ℝ := 1 - nestedFaceCutoffBCF w 0

@[simp] theorem cellInteriorCutoff_apply (w : ℝ) (x : Space) :
    cellInteriorCutoff w x = 1 - nestedFaceCutoff w 0 x := rfl

theorem cellInteriorCutoff_zero_on_inner {w : ℝ} (hw : 0 < w) {x : Space}
    (hx : x ∈ stripe (w / (8 * Real.pi))) : cellInteriorCutoff w x = 0 := by
  simp [nestedFaceCutoff_eq_one_on_inner hw hx]

theorem cellInteriorCutoff_periodic (w : ℝ) :
    Bloch.Periodic 1 (fun x => (cellInteriorCutoff w x : ℂ)) := by
  apply blochPeriodic_of_invariant
  intro n x
  simp [nestedFaceCutoff_periodic w 0 n x]

theorem cellInteriorCutoff_smooth (w : ℝ) :
    ContDiff ℝ 2 (fun x => (cellInteriorCutoff w x : ℂ)) := by
  have hf := nestedFaceCutoffBCF_smooth w 0
  have h : (fun x => (cellInteriorCutoff w x : ℂ)) =
      fun x => (1 : ℂ) - (nestedFaceCutoffBCF w 0 x : ℂ) := by
    funext x
    change ((1 - nestedFaceCutoffBCF w 0 x : ℝ) : ℂ) = _
    rw [Complex.ofReal_sub, Complex.ofReal_one]
  rw [h]
  exact contDiff_const.sub hf

/-- The derivative of the complementary cutoff is the negative initial derivative. -/
def cellInteriorCutoffDerivative {w : ℝ} (hw : 0 < w) (i : Fin 3) : Space →ᵇ ℝ :=
  -nestedFaceCutoffDerivative hw (j := 0) (by decide) i

theorem cellInteriorCutoffDerivative_eq {w : ℝ} (hw : 0 < w) (i : Fin 3) (x : Space) :
    (cellInteriorCutoffDerivative hw i x : ℂ) =
      Bloch.partialD i (fun y => (cellInteriorCutoff w y : ℂ)) x := by
  change ((-(nestedFaceCutoffDerivative hw (j := 0) (by decide) i x) : ℝ) : ℂ) = _
  rw [Complex.ofReal_neg, nestedFaceCutoffDerivative_eq]
  unfold Bloch.partialD
  have h : (fun x => (cellInteriorCutoff w x : ℂ)) =
      fun x => (1 : ℂ) - (nestedFaceCutoffBCF w 0 x : ℂ) := by
    funext x
    change ((1 - nestedFaceCutoffBCF w 0 x : ℝ) : ℂ) = _
    rw [Complex.ofReal_sub, Complex.ofReal_one]
  rw [h, fderiv_const_sub (1 : ℂ)]
  rfl

theorem cellInteriorCutoffDerivative_periodic {w : ℝ} (hw : 0 < w) (i : Fin 3) :
    Bloch.Periodic 1 (fun x => (cellInteriorCutoffDerivative hw i x : ℂ)) := by
  simp_rw [cellInteriorCutoffDerivative_eq]
  exact (cellInteriorCutoff_periodic w).partialD i

theorem cellInteriorCutoffDerivative_localized {w : ℝ} (hw : 0 < w) (i : Fin 3) (x : Space) :
    |cellInteriorCutoffDerivative hw i x| ≤
      faceCutoffDerivativeConstant / w * |nestedFaceCutoffBCF w 1 x| := by
  change |-nestedFaceCutoffDerivative hw (j := 0) (by decide) i x| ≤ _
  rw [abs_neg]
  exact nestedFaceCutoffDerivative_localized hw (j := 0) (by decide) i x

end Maxwell.CollarSmoothing
