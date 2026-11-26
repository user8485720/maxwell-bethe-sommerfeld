import Maxwell.PlaneCorrectors
import Maxwell.ScalarCorrectors
import Maxwell.ScalarMaterial

/-! # Physical plane-wave correctors for the scalar dielectric sequence -/

noncomputable section
namespace Maxwell.ScalarTransfer

open Filter
open scoped BoundedContinuousFunction ContDiff Topology

private def scaledReal (d : ℝ) (f : Space → ℝ) : Bloch.ScalarField :=
  fun x => (d * f x : ℝ)

private theorem scaledReal_contDiff {f : Space → ℝ} {s : WithTop ℕ∞}
    (hf : ContDiff ℝ s f) (d : ℝ) : ContDiff ℝ s (scaledReal d f) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hf)

private theorem scaledReal_continuous {f : Space → ℝ}
    (hf : Continuous f) (d : ℝ) : Continuous (scaledReal d f) :=
  Complex.continuous_ofReal.comp (continuous_const.mul hf)

private theorem partialD_scaledReal {f : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (d : ℝ) (j : Fin 3) :
    Bloch.partialD j (scaledReal d f) x = (d * part f j x : ℝ) := by
  have hg : HasFDerivAt (fun y => d * f y) (d • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_smul d
  have hh := (Complex.ofRealCLM.hasFDerivAt (x := d * f x)).comp x hg
  change fderiv ℝ (Complex.ofRealCLM ∘ (fun y => d * f y)) x (axis j) = _
  rw [hh.fderiv]
  rfl

private theorem curl_scaledReal {f : Fin 3 → Space → ℝ} {x : Space}
    (hf : ∀ j, DifferentiableAt ℝ (f j) x) (d : ℝ) (j : Fin 3) :
    Bloch.curl (fun k => scaledReal d (f k)) j x = (d * cellCurl f j x : ℝ) := by
  fin_cases j <;>
    simp [Bloch.curlWith, cellCurl, partialD_scaledReal (hf _), mul_sub]

private theorem norm_scaledReal (d : ℝ) (hd : 0 ≤ d) (f : Space → ℝ) (x : Space) :
    ‖scaledReal d f x‖ = d * |f x| := by
  rw [scaledReal, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hd]

private theorem tendsto_succ_inv (K : ℝ) :
    Tendsto (fun n : ℕ => K / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hsucc : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have h := (tendsto_inv_atTop_zero.comp hsucc).const_mul K
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using h


private theorem scaledReal_periodic {P : ℝ} {f : Space → ℝ}
    (hp : RealLatticePeriodic P f) (d : ℝ) : Bloch.Periodic P (scaledReal d f) := by
  intro n x
  simp only [scaledReal, hp n x]

private theorem axisPolarization_cast (i j : Fin 3) :
    Fiber.axisPolarization i j = (axis i j : ℂ) := by
  by_cases h : j = i <;> simp [axis, Pi.single_apply, h]

set_option maxHeartbeats 1000000 in
/-- The smooth cosine-product scalar materials come with physical periodic
constitutive correctors in each coordinate direction. Their potentials and
residual are bounded by a common constant times the inverse microscopic scale. -/
def scalarMaterial_plane_data {P : ℕ} (hP : 0 < P) {v : ℝ}
    (hv : 0 < v) (hv' : v ≤ 1 / 100) (b : Fin 3 → Space →ᵇ ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (b i : Space → ℝ))
    (hb : ∀ i x, |b i x - 1| ≤ 3 * v)
    (hp : ∀ i, Bloch.Periodic P (fun x => (b i x : ℂ))) :
    Fiber.PhysicalPlaneCorrectors P (scalarMaterial hv hv' b hs hb) b := by
  let c := 1 + 6 * v
  let lam (i : Fin 3) : Space → ℝ := b i
  have hc : 0 < c := by dsimp [c]; positivity
  have hr : ∀ i x, 0 < lam i x ∧ lam i x < c := weak_diagonal_range hv hv' b hb
  have hp' (i : Fin 3) : RealLatticePeriodic P (lam i) :=
    fun n x => Complex.ofReal_injective (hp i n x)
  let d (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have hd (n : ℕ) : 0 ≤ d n := inv_nonneg.mpr (Nat.cast_nonneg _)
  let q (n : ℕ) (i : Fin 3) := diagonalLift ((n + 1 : ℕ) : ℝ) (jointQAxis c lam i)
  let ψ (n : ℕ) (i j : Fin 3) := diagonalLift ((n + 1 : ℕ) : ℝ) (jointPsiAxis c lam i j)
  let ρ (n : ℕ) (i j : Fin 3) := diagonalLift ((n + 1 : ℕ) : ℝ) (jointResidual c lam i j)
  have hq (n : ℕ) (i : Fin 3) : ContDiff ℝ ∞ (q n i) := physicalQ_smooth hc lam hs hr i _
  have hψ (n : ℕ) (i j : Fin 3) : ContDiff ℝ ∞ (ψ n i j) :=
    physicalPsi_smooth hc lam hs hr i j _
  let hdata := physical_corrector_uniform hc lam hs hr hP hp'
  let K := Classical.choose hdata
  have hK := Classical.choose_spec hdata
  have hbound (n : ℕ) (i j : Fin 3) (x : Space) :=
    hK.2 i j (n + 1) (Nat.succ_pos n) x
  have hscaled (n : ℕ) {f : Space → ℝ} {x : Space} (h : |f x| ≤ K) :
      ‖scaledReal (d n) f x‖ ≤ K / ((n + 1 : ℕ) : ℝ) := by
    rw [norm_scaledReal _ (hd n), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h (hd n)
  refine
    { Q := fun n i => scaledReal (d n) (q n i)
      Ψ := fun n i j => scaledReal (d n) (ψ n i j)
      r := fun n i j => scaledReal (d n) (ρ n i j)
      Q_periodic := fun n i => scaledReal_periodic (physicalQ_periodic c lam hp' i (n+1)) _
      Q_smooth := fun n i => contDiff_infty.mp (scaledReal_contDiff (hq n i) _) 3
      Ψ_periodic := fun n i j => scaledReal_periodic (physicalPsi_periodic c lam hp' i j (n+1)) _
      Ψ_smooth := fun n i j => contDiff_infty.mp (scaledReal_contDiff (hψ n i j) _) 2
      r_periodic := fun n i j => scaledReal_periodic (physicalResidual_periodic c lam hp' i j (n+1)) _
      r_continuous := fun n i j =>
        scaledReal_continuous (physicalResidual_continuous hc lam hs hr i j _) _
      η := fun n => K / ((n + 1 : ℕ) : ℝ)
      η_tendsto := tendsto_succ_inv K
      Q_bound := fun n i x => hscaled n (f := q n i) (x := x) (hbound n i i x).1
      Ψ_bound := fun n i j x => hscaled n (f := ψ n i j) (x := x) (hbound n i j x).2.1
      r_bound := fun n i j x => hscaled n (f := ρ n i j) (x := x) (hbound n i j x).2.2.2.1
      B := K
      grad_bound := ?_
      constitutive := ?_ }
  · intro n i j x
    rw [partialD_scaledReal ((hq n i).differentiable (by simp) x), Complex.norm_real,
      Real.norm_eq_abs]
    exact (hbound n i j x).2.2.1
  · intro n i j x
    change (scalar c lam (n+1) x : ℂ) *
        (Fiber.axisPolarization i j + Bloch.partialD j (scaledReal (d n) (q n i)) x) =
      (b j x : ℂ) * Fiber.axisPolarization i j +
        Bloch.curl (fun k => scaledReal (d n) (ψ n i k)) j x +
        scaledReal (d n) (ρ n i j) x
    rw [axisPolarization_cast, partialD_scaledReal ((hq n i).differentiable (by simp) x),
      curl_scaledReal (fun k => (hψ n i k).differentiable (by simp) x)]
    have haxis : lam i x * axis i j = lam j x * axis i j := by
      by_cases h : j = i <;> simp [axis, Pi.single_apply, h]
    have h := physical_axis_corrector hc lam hs hr i j (n + 1) (Nat.succ_pos n) x
    rw [haxis] at h
    unfold scaledReal
    simpa only [Complex.ofReal_mul, Complex.ofReal_add] using congrArg Complex.ofReal h

end Maxwell.ScalarTransfer
