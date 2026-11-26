import Maxwell.ScalarTransfer
import Maxwell.Bloch

/-! # Spatial correctors in each electric direction -/

noncomputable section
namespace Maxwell.ScalarTransfer

open Set
open scoped ContDiff

private def rotate (e : Fin 3) : Space →L[ℝ] Space :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (j + e))

@[simp] private theorem rotate_apply (e : Fin 3) (x : Space) (j : Fin 3) :
    rotate e x j = x (j + e) := rfl

@[simp] private theorem rotate_axis (e i : Fin 3) :
    rotate e (axis i) = axis (i - e) := by
  ext j
  simp only [rotate_apply, axis, Pi.single_apply]
  simp only [← eq_sub_iff_add_eq]

private def rotateFast (e : Fin 3) : Space × Space →L[ℝ] Space × Space :=
  (ContinuousLinearMap.fst ℝ Space Space).prod
    ((rotate e).comp (ContinuousLinearMap.snd ℝ Space Space))

/-- Two-scale electric potential for the Cartesian displacement direction `e`. -/
def jointQAxis (c : ℝ) (lam : Fin 3 → Space → ℝ) (e : Fin 3) (u : Space × Space) : ℝ :=
  jointQ c (fun j => lam (j + e)) (rotateFast e u)

/-- Component `i` of the two-scale vector potential for displacement direction `e`. -/
def jointPsiAxis (c : ℝ) (lam : Fin 3 → Space → ℝ) (e i : Fin 3) (u : Space × Space) : ℝ :=
  jointPsi c (fun j => lam (j + e)) (i - e) (rotateFast e u)

/-- The frozen two-scale scalar dielectric. -/
def jointScalar (c : ℝ) (lam : Fin 3 → Space → ℝ) (u : Space × Space) : ℝ :=
  c * ∏ i, factor (amplitude c (lam i u.1)) (u.2 i)

@[simp] theorem jointScalar_diagonal (c : ℝ) (lam : Fin 3 → Space → ℝ) (L : ℕ) (x : Space) :
    diagonalLift L (jointScalar c lam) x = scalar c lam L x := rfl

theorem jointQAxis_smooth {c : ℝ} (hc : 0 < c) (lam : Fin 3 → Space → ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (e : Fin 3) : ContDiff ℝ ∞ (jointQAxis c lam e) := by
  exact (joint_smooth hc (fun j => lam (j + e)) (fun j => hs _) (fun j => hr _)).1.comp
    (rotateFast e).contDiff

theorem jointPsiAxis_smooth {c : ℝ} (hc : 0 < c) (lam : Fin 3 → Space → ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (e i : Fin 3) : ContDiff ℝ ∞ (jointPsiAxis c lam e i) := by
  exact ((joint_smooth hc (fun j => lam (j + e)) (fun j => hs _) (fun j => hr _)).2 (i - e)).comp
    (rotateFast e).contDiff

private theorem jointScalar_continuous {c : ℝ} (hc : 0 < c) (lam : Fin 3 → Space → ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c) :
    Continuous (jointScalar c lam) := by
  have h (i : Fin 3) : Continuous (fun u : Space × Space =>
      factor (amplitude c (lam i u.1)) (u.2 i)) := by
    have hA := (amplitude_smooth hc (lam i) (hs i) (hr i)).continuous.comp
      (continuous_fst : Continuous (Prod.fst : Space × Space → Space))
    unfold factor
    fun_prop
  unfold jointScalar
  fun_prop

private theorem fast_axis_rotated (e i : Fin 3) (f : Space × Space → ℝ) (x y : Space)
    (hf : DifferentiableAt ℝ f (x, rotate e y)) :
    fderiv ℝ (fun u => f (rotateFast e u)) (x,y) (0,axis i) =
      part (fun z => f (x,z)) (i-e) (rotate e y) := by
  rw [show (fun u => f (rotateFast e u)) = f ∘ rotateFast e from rfl,
      (hf.hasFDerivAt.comp (x,y) (rotateFast e).hasFDerivAt).fderiv]
  unfold part
  change fderiv ℝ f (x, rotate e y) (0, rotate e (axis i)) =
    fderiv ℝ (f ∘ fun z => (x,z)) (rotate e y) (axis (i-e))
  rw [(hf.hasFDerivAt.comp (rotate e y)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (rotate e y))).fderiv]
  simp [ContinuousLinearMap.comp_apply]

private theorem scalar_rotated (c : ℝ) (lam : Fin 3 → Space → ℝ) (e : Fin 3) (x y : Space) :
    jointScalar c lam (x,y) = material c
      (amplitude c (lam e x)) (amplitude c (lam (1+e) x)) (amplitude c (lam (2+e) x))
      (rotate e y 0) (rotate e y 1) (rotate e y 2) := by
  let f (j : Fin 3) := factor (amplitude c (lam j x)) (y j)
  simp only [rotate_apply, zero_add]
  change c * (∏ j, f j) = c * f e * f (1+e) * f (2+e)
  have h := Equiv.prod_comp (Equiv.addRight e) f
  change (∏ j, f (j+e)) = ∏ j, f j at h
  rw [Fin.prod_univ_three, zero_add] at h
  rw [← h]
  ring

private theorem axis_rotate_component (e i : Fin 3) : axis 0 (i-e) = axis e i := by
  simp only [axis, Pi.single_apply]
  simp only [sub_eq_zero]

/-- The frozen cell equation in every electric direction. -/
theorem frozen_axis_identity {c : ℝ} (hc : 0 < c) (lam : Fin 3 → Space → ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (e i : Fin 3) (x y : Space) :
    jointScalar c lam (x,y) *
      (axis e i + fderiv ℝ (jointQAxis c lam e) (x,y) (0,axis i)) =
      lam e x * axis e i +
        (fderiv ℝ (jointPsiAxis c lam e (i+2)) (x,y) (0,axis (i+1)) -
         fderiv ℝ (jointPsiAxis c lam e (i+1)) (x,y) (0,axis (i+2))) := by
  obtain ⟨hq, hpsi⟩ := joint_smooth hc (fun j => lam (j+e)) (fun j => hs _) (fun j => hr _)
  unfold jointQAxis jointPsiAxis
  rw [fast_axis_rotated _ _ _ _ _ (hq.differentiable (by simp) _),
    fast_axis_rotated _ _ _ _ _ ((hpsi _).differentiable (by simp) _),
    fast_axis_rotated _ _ _ _ _ ((hpsi _).differentiable (by simp) _),
    scalar_rotated]
  have h1 : i + 1 - e = (i-e) + 1 := by abel
  have h2 : i + 2 - e = (i-e) + 2 := by abel
  rw [h1, h2, ← axis_rotate_component e i]
  simpa [jointQ, jointPsi, cellCurl] using
    cell_flux_vector hc (hr e x).1 (hr e x).2.le
      (amplitude c (lam (1+e) x)) (amplitude c (lam (2+e) x)) (i-e) (rotate e y)

/-- The slow-derivative residual in the constitutive identity. -/
def jointResidual (c : ℝ) (lam : Fin 3 → Space → ℝ) (e i : Fin 3) (u : Space × Space) : ℝ :=
  jointScalar c lam u * fderiv ℝ (jointQAxis c lam e) u (axis i, 0) -
    (fderiv ℝ (jointPsiAxis c lam e (i+2)) u (axis (i+1), 0) -
     fderiv ℝ (jointPsiAxis c lam e (i+1)) u (axis (i+2), 0))

/-- Exact constitutive identity with a slow derivative error divided by the integer scale. -/
theorem physical_axis_corrector {c : ℝ} (hc : 0 < c) (lam : Fin 3 → Space → ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (e i : Fin 3) (L : ℕ) (hL : 0 < L) (x : Space) :
    scalar c lam L x *
      (axis e i + (L:ℝ)⁻¹ * part (diagonalLift L (jointQAxis c lam e)) i x) =
      lam e x * axis e i +
        (L:ℝ)⁻¹ * cellCurl (fun k => diagonalLift L (jointPsiAxis c lam e k)) i x +
        (L:ℝ)⁻¹ * diagonalLift L (jointResidual c lam e i) x := by
  exact two_scale_component (L:ℝ) (scalar c lam L x) (lam e x) (by exact_mod_cast hL.ne')
    (jointQAxis c lam e) (jointPsiAxis c lam e (i+1)) (jointPsiAxis c lam e (i+2)) x i (i+1) (i+2)
    (axis e i) ((jointQAxis_smooth hc lam hs hr e).differentiable (by simp) _)
    ((jointPsiAxis_smooth hc lam hs hr e (i+1)).differentiable (by simp) _)
    ((jointPsiAxis_smooth hc lam hs hr e (i+2)).differentiable (by simp) _)
    (frozen_axis_identity hc lam hs hr e i x ((L:ℝ) • x))

/-- A real spatial profile with lattice period `P`. -/
def RealLatticePeriodic (P : ℝ) (f : Space → ℝ) : Prop :=
  ∀ n : Fin 3 → ℤ, Function.Periodic f (Bloch.latticeVector P n)

theorem RealLatticePeriodic.complexOfReal {P : ℝ} {f : Space → ℝ}
    (hp : RealLatticePeriodic P f) : Bloch.Periodic P (fun x => (f x : ℂ)) :=
  fun n x => congrArg Complex.ofReal (hp n x)

private def jointShift (P : ℝ) (n m : Fin 3 → ℤ) : Space × Space :=
  (Bloch.latticeVector P n, Bloch.latticeVector 1 m)

private theorem sinePrimitive_periodic (h : ℝ) : Function.Periodic (sinePrimitive h) 1 := by
  intro t
  simp [sinePrimitive, mul_add, Real.sin_add_two_pi]

private theorem jointQ_periodic {P : ℝ} (c : ℝ) (lam : Fin 3 → Space → ℝ)
    (hp : ∀ i, RealLatticePeriodic P (lam i)) (e : Fin 3) (n m : Fin 3 → ℤ) :
    Function.Periodic (jointQAxis c lam e) (jointShift P n m) := by
  intro u
  change potential (lam (0+e) (u.1 + Bloch.latticeVector P n) / c)
    (amplitude c (lam (0+e) (u.1 + Bloch.latticeVector P n)))
    (u.2 (0+e) + 1 * (m (0+e) : ℝ)) = _
  rw [hp (0+e) n u.1, one_mul]
  simpa only [zsmul_one, mul_one] using ((potential_periodic (lam (0+e) u.1 / c)
    (amplitude c (lam (0+e) u.1))).int_mul (m (0+e))) (u.2 (0+e))

private theorem jointPsi_periodic {P : ℝ} (c : ℝ) (lam : Fin 3 → Space → ℝ)
    (hp : ∀ i, RealLatticePeriodic P (lam i)) (e i : Fin 3) (n m : Fin 3 → ℤ) :
    Function.Periodic (jointPsiAxis c lam e i) (jointShift P n m) := by
  intro u
  let y : Space := rotate e u.2
  let a (j : Fin 3) := amplitude c (lam (j+e) u.1)
  let s := lam (0+e) u.1
  change cellPsi (lam (0+e) (u.1 + Bloch.latticeVector P n))
    (amplitude c (lam (1+e) (u.1 + Bloch.latticeVector P n)))
    (amplitude c (lam (2+e) (u.1 + Bloch.latticeVector P n))) (i-e)
    (rotate e (u.2 + Bloch.latticeVector 1 m)) = cellPsi s (a 1) (a 2) (i-e) y
  rw [hp (0+e) n u.1, hp (1+e) n u.1, hp (2+e) n u.1]
  change cellPsi s (a 1) (a 2) (i-e)
    (rotate e (u.2 + Bloch.latticeVector 1 m)) = _
  have h (j : Fin 3) : rotate e (u.2 + Bloch.latticeVector 1 m) j =
      y j + (m (j+e) : ℝ) := by simp [y, Bloch.latticeVector]
  have h₁ : sinePrimitive (a 1) (rotate e (u.2 + Bloch.latticeVector 1 m) 1) =
      sinePrimitive (a 1) (y 1) := by
    rw [h]
    simpa only [zsmul_one, mul_one] using ((sinePrimitive_periodic (a 1)).int_mul (m (1+e))) (y 1)
  have h₂ : sinePrimitive (a 2) (rotate e (u.2 + Bloch.latticeVector 1 m) 2) =
      sinePrimitive (a 2) (y 2) := by
    rw [h]
    simpa only [zsmul_one, mul_one] using ((sinePrimitive_periodic (a 2)).int_mul (m (2+e))) (y 2)
  have h₃ : factor (a 2) (rotate e (u.2 + Bloch.latticeVector 1 m) 2) =
      factor (a 2) (y 2) := by
    rw [h]
    simpa only [zsmul_one, mul_one] using ((factor_periodic (a 2)).int_mul (m (2+e))) (y 2)
  generalize i-e = j
  fin_cases j
  · rfl
  · change -(s * sinePrimitive (a 2) (rotate e (u.2 + Bloch.latticeVector 1 m) 2)) =
      -(s * sinePrimitive (a 2) (y 2))
    rw [h₂]
  · change s * (sinePrimitive (a 1) (rotate e (u.2 + Bloch.latticeVector 1 m) 1) *
      factor (a 2) (rotate e (u.2 + Bloch.latticeVector 1 m) 2)) =
      s * (sinePrimitive (a 1) (y 1) * factor (a 2) (y 2))
    rw [h₁, h₃]

private theorem jointScalar_periodic {P : ℝ} (c : ℝ) (lam : Fin 3 → Space → ℝ)
    (hp : ∀ i, RealLatticePeriodic P (lam i)) (n m : Fin 3 → ℤ) :
    Function.Periodic (jointScalar c lam) (jointShift P n m) := by
  intro u
  unfold jointScalar
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change factor (amplitude c (lam i (u.1 + Bloch.latticeVector P n)))
    (u.2 i + 1 * (m i : ℝ)) = _
  rw [hp i n u.1, one_mul]
  simpa only [zsmul_one, mul_one] using ((factor_periodic (amplitude c (lam i u.1))).int_mul (m i)) (u.2 i)

private theorem periodic_fderiv {u : Space × Space → ℝ} {a : Space × Space}
    (h : Function.Periodic u a) : Function.Periodic (fderiv ℝ u) a := by
  intro x
  have he : (fun y => u (y + a)) = u := funext h
  simpa only [he] using (fderiv_comp_add_right (𝕜 := ℝ) (f := u) (x := x) a).symm

private theorem diagonal_periodic {P : ℕ} {u : Space × Space → ℝ}
    (hp : ∀ n m, Function.Periodic u (jointShift P n m)) (L : ℕ) :
    RealLatticePeriodic P (diagonalLift L u) := by
  intro n x
  have he : ((L:ℝ) • (x + Bloch.latticeVector P n)) =
      (L:ℝ) • x + Bloch.latticeVector 1 (fun j => (L:ℤ) * (P:ℤ) * n j) := by
    ext j
    simp [Bloch.latticeVector]
    ring
  unfold diagonalLift
  rw [he]
  exact hp n (fun j => (L:ℤ) * (P:ℤ) * n j) (x, (L:ℝ) • x)

/-- The physical electric potential is smooth at each finite microfrequency. -/
theorem physicalQ_smooth {c : ℝ} (hc : 0 < c) (lam : Fin 3 → Space → ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (e : Fin 3) (L : ℝ) : ContDiff ℝ ∞ (diagonalLift L (jointQAxis c lam e)) :=
  (jointQAxis_smooth hc lam hs hr e).comp (by fun_prop)

/-- The physical vector potential is smooth at each finite microfrequency. -/
theorem physicalPsi_smooth {c : ℝ} (hc : 0 < c) (lam : Fin 3 → Space → ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (e i : Fin 3) (L : ℝ) : ContDiff ℝ ∞ (diagonalLift L (jointPsiAxis c lam e i)) :=
  (jointPsiAxis_smooth hc lam hs hr e i).comp (by fun_prop)

/-- The diagonal electric potential retains the integer spatial period. -/
theorem physicalQ_periodic {P : ℕ} (c : ℝ) (lam : Fin 3 → Space → ℝ)
    (hp : ∀ i, RealLatticePeriodic P (lam i)) (e : Fin 3) (L : ℕ) :
    RealLatticePeriodic P (diagonalLift L (jointQAxis c lam e)) :=
  diagonal_periodic (jointQ_periodic c lam hp e) L

/-- The diagonal vector potential retains the integer spatial period. -/
theorem physicalPsi_periodic {P : ℕ} (c : ℝ) (lam : Fin 3 → Space → ℝ)
    (hp : ∀ i, RealLatticePeriodic P (lam i)) (e i : Fin 3) (L : ℕ) :
    RealLatticePeriodic P (diagonalLift L (jointPsiAxis c lam e i)) :=
  diagonal_periodic (jointPsi_periodic c lam hp e i) L

private theorem floor_remainder (P x : ℝ) (hP : 0 < P) :
    0 ≤ x - P * (⌊x / P⌋ : ℝ) ∧ x - P * (⌊x / P⌋ : ℝ) ≤ P := by
  have hl := (le_div_iff₀ hP).mp (Int.floor_le (x / P))
  have hu := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (x / P))
  rw [add_mul, one_mul] at hu
  constructor <;> linarith

private theorem periodic_compact_bound {E : Type*} [NormedAddCommGroup E]
    {P : ℝ} (hP : 0 < P) (f : Space × Space → E) (hf : Continuous f)
    (hp : ∀ n m, Function.Periodic f (jointShift P n m)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖f u‖ ≤ C := by
  let K := Icc (0 : Space × Space) ((fun _ => P), (fun _ => 1))
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact K).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun u => ?_⟩
  let n (i : Fin 3) := ⌊u.1 i / P⌋
  let m (i : Fin 3) := ⌊u.2 i / (1 : ℝ)⌋
  let w := u - jointShift P n m
  have hw₁ (i : Fin 3) : 0 ≤ w.1 i ∧ w.1 i ≤ P := floor_remainder P (u.1 i) hP
  have hw₂ (i : Fin 3) : 0 ≤ w.2 i ∧ w.2 i ≤ 1 := floor_remainder 1 (u.2 i) (by norm_num)
  have hw : w ∈ K :=
    ⟨⟨fun i => (hw₁ i).1, fun i => (hw₂ i).1⟩, ⟨fun i => (hw₁ i).2, fun i => (hw₂ i).2⟩⟩
  have he : w + jointShift P n m = u := sub_add_cancel _ _
  rw [← he, hp n m w]
  exact (hB w hw).trans (le_max_left _ _)

private theorem continuous_joint_partial {f : Space × Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (d : Space × Space) :
    Continuous (fun u => fderiv ℝ f u d) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem jointResidual_continuous {c : ℝ} (hc : 0 < c) (lam : Fin 3 → Space → ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (e i : Fin 3) : Continuous (jointResidual c lam e i) := by
  unfold jointResidual
  exact ((jointScalar_continuous hc lam hs hr).mul
    (continuous_joint_partial (jointQAxis_smooth hc lam hs hr e) _)).sub
    ((continuous_joint_partial (jointPsiAxis_smooth hc lam hs hr e (i+2)) _).sub
      (continuous_joint_partial (jointPsiAxis_smooth hc lam hs hr e (i+1)) _))

private theorem jointResidual_periodic {P : ℝ} (c : ℝ) (lam : Fin 3 → Space → ℝ)
    (hp : ∀ i, RealLatticePeriodic P (lam i)) (e i : Fin 3) (n m : Fin 3 → ℤ) :
    Function.Periodic (jointResidual c lam e i) (jointShift P n m) := by
  intro u
  unfold jointResidual
  rw [jointScalar_periodic c lam hp n m u,
    periodic_fderiv (jointQ_periodic c lam hp e n m) u,
    periodic_fderiv (jointPsi_periodic c lam hp e (i+2) n m) u,
    periodic_fderiv (jointPsi_periodic c lam hp e (i+1) n m) u]

/-- The slow residual retains the integer spatial period at each finite scale. -/
theorem physicalResidual_periodic {P : ℕ} (c : ℝ) (lam : Fin 3 → Space → ℝ)
    (hp : ∀ i, RealLatticePeriodic P (lam i)) (e i : Fin 3) (L : ℕ) :
    RealLatticePeriodic P (diagonalLift L (jointResidual c lam e i)) :=
  diagonal_periodic (jointResidual_periodic c lam hp e i) L

theorem physicalResidual_continuous {c : ℝ} (hc : 0 < c) (lam : Fin 3 → Space → ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    (e i : Fin 3) (L : ℝ) : Continuous (diagonalLift L (jointResidual c lam e i)) :=
  (jointResidual_continuous hc lam hs hr e i).comp (by fun_prop)

private theorem component_bounds {c : ℝ} (hc : 0 < c) (lam : Fin 3 → Space → ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    {P : ℕ} (hP : 0 < P) (hp : ∀ i, RealLatticePeriodic P (lam i)) (e i : Fin 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (L : ℕ), 0 < L → ∀ x,
      |diagonalLift L (jointQAxis c lam e) x| ≤ K ∧
      |diagonalLift L (jointPsiAxis c lam e i) x| ≤ K ∧
      |(L:ℝ)⁻¹ * part (diagonalLift L (jointQAxis c lam e)) i x| ≤ K ∧
      |diagonalLift L (jointResidual c lam e i) x| ≤ K := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hQ := jointQAxis_smooth hc lam hs hr e
  obtain ⟨Q, hQ₀, hQb⟩ := periodic_compact_bound hPr _ hQ.continuous
    (jointQ_periodic c lam hp e)
  obtain ⟨Ψ, hΨ₀, hΨb⟩ := periodic_compact_bound hPr _
    (jointPsiAxis_smooth hc lam hs hr e i).continuous (jointPsi_periodic c lam hp e i)
  obtain ⟨R, hR₀, hRb⟩ := periodic_compact_bound hPr _
    (jointResidual_continuous hc lam hs hr e i) (jointResidual_periodic c lam hp e i)
  have hder (d : Space × Space) : ∀ n m, Function.Periodic
      (fun u => fderiv ℝ (jointQAxis c lam e) u d) (jointShift P n m) := by
    intro n m u
    exact congrArg (fun A : Space × Space →L[ℝ] ℝ => A d)
      (periodic_fderiv (jointQ_periodic c lam hp e n m) u)
  obtain ⟨S, hS₀, hSb⟩ := periodic_compact_bound hPr _
    (continuous_joint_partial hQ (axis i,0)) (hder (axis i,0))
  obtain ⟨F, hF₀, hFb⟩ := periodic_compact_bound hPr _
    (continuous_joint_partial hQ (0,axis i)) (hder (0,axis i))
  let K := Q + Ψ + R + S + F
  refine ⟨K, by dsimp [K]; positivity, fun L hL x => ?_⟩
  let u : Space × Space := (x, (L:ℝ) • x)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hinv : (L:ℝ)⁻¹ ≤ 1 := by simpa using inv_anti₀ (show (0 : ℝ) < 1 by norm_num) hL1
  have hsp : |(L:ℝ)⁻¹ * fderiv ℝ (jointQAxis c lam e) u (axis i,0)| ≤ S := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hLr.le)]
    exact ((mul_le_mul_of_nonneg_right hinv (abs_nonneg _)).trans_eq (one_mul _)).trans (hSb u)
  have hd :
      (L:ℝ)⁻¹ * part (diagonalLift L (jointQAxis c lam e)) i x =
        (L:ℝ)⁻¹ * fderiv ℝ (jointQAxis c lam e) u (axis i,0) +
          fderiv ℝ (jointQAxis c lam e) u (0,axis i) := by
    unfold part
    rw [diagonal_derivative _ _ _ _ (hQ.differentiable (by simp) _)]
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hLr.ne', one_mul]
  refine ⟨(hQb u).trans (by dsimp [K]; linarith),
    (hΨb u).trans (by dsimp [K]; linarith), ?_, (hRb u).trans (by dsimp [K]; linarith)⟩
  rw [hd]
  exact ((abs_add_le _ _).trans (add_le_add hsp (hFb u))).trans (by dsimp [K]; linarith)

/-- All directions and all positive integer microfrequencies share bounds on the two
potentials, the scaled electric gradient, and the residual. The unscaled residual
contributes a pointwise constitutive defect bounded by K / L. -/
theorem physical_corrector_uniform {c : ℝ} (hc : 0 < c) (lam : Fin 3 → Space → ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (hr : ∀ i x, 0 < lam i x ∧ lam i x < c)
    {P : ℕ} (hP : 0 < P) (hp : ∀ i, RealLatticePeriodic P (lam i)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (e i : Fin 3) (L : ℕ), 0 < L → ∀ x,
      |diagonalLift L (jointQAxis c lam e) x| ≤ K ∧
      |diagonalLift L (jointPsiAxis c lam e i) x| ≤ K ∧
      |(L:ℝ)⁻¹ * part (diagonalLift L (jointQAxis c lam e)) i x| ≤ K ∧
      |diagonalLift L (jointResidual c lam e i) x| ≤ K ∧
      |scalar c lam L x * (axis e i + (L:ℝ)⁻¹ * part (diagonalLift L (jointQAxis c lam e)) i x) -
        (lam e x * axis e i +
          (L:ℝ)⁻¹ * cellCurl (fun k => diagonalLift L (jointPsiAxis c lam e k)) i x)| ≤
        K / (L:ℝ) := by
  choose C hC₀ hC using fun e i => component_bounds hc lam hs hr hP hp e i
  let K := ∑ e : Fin 3, ∑ i : Fin 3, C e i
  refine ⟨K, Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun i _ => hC₀ e i, ?_⟩
  intro e i L hL x
  have hi : C e i ≤ ∑ j : Fin 3, C e j :=
    Finset.single_le_sum (f := C e) (fun j _ => hC₀ e j) (Finset.mem_univ i)
  have he : (∑ j : Fin 3, C e j) ≤ K :=
    Finset.single_le_sum (f := fun e => ∑ j : Fin 3, C e j)
      (fun k _ => Finset.sum_nonneg fun j _ => hC₀ k j) (Finset.mem_univ e)
  have hK := hi.trans he
  obtain ⟨hq, hpsi, hgrad, hrb⟩ := hC e i L hL x
  refine ⟨hq.trans hK, hpsi.trans hK, hgrad.trans hK, hrb.trans hK, ?_⟩
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  rw [physical_axis_corrector hc lam hs hr e i L hL x, add_sub_cancel_left,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr hLr.le), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hrb.trans hK) (inv_nonneg.mpr hLr.le)

end Maxwell.ScalarTransfer
