import Maxwell.FloquetEstimate
import Maxwell.CompactCore

/-! # From a uniform quasiperiodic pair estimate to the physical Maxwell resolvent -/
noncomputable section
namespace Maxwell.Bloch
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal ContDiff BoundedContinuousFunction
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem reducedMomentum_surjective {T : ℝ} (hT : 0 < T) : Function.Surjective (reducedMomentum T) := by
  intro q
  have hex (j : Axis) : ∃ r : ℝ, (r : UnitAddCircle) = q j :=
    QuotientAddGroup.mk_surjective (q j)
  choose r hr using hex
  refine ⟨fun j => (2 * Real.pi * r j) / T, ?_⟩
  funext j
  simp only [reducedMomentum]
  rw [show T * (2 * Real.pi * r j / T) / (2 * Real.pi) = r j by field_simp]
  exact hr j

/-- Squared vector field norm on one physical period cell. -/
def cellMass (T : ℝ) (F : VectorField) : ℝ≥0∞ :=
  ∑ i, ∫⁻ x in cellAt T 0, ENNReal.ofReal (‖F i x‖ ^ 2)

def periodicTransform (T : ℝ) (q : BrillouinTorus) (F : VectorField) : VectorField :=
  fun i => floquetAt T q (F i)

/-- Relates the chosen physical representatives to the ambient Hilbert space. -/
def IsFieldRep (u : Maxwell.Field) (F : VectorField) : Prop :=
  ∀ i, ⇑(u i) =ᵐ[volume] F i

theorem ofReal_L2_norm_sq (u : Maxwell.ScalarL2) :
    ENNReal.ofReal (‖u‖ ^ 2) = ∫⁻ x : Space, ENNReal.ofReal (‖u x‖ ^ 2) := by
  have hi := L2.integrable_inner (𝕜 := ℂ) u u
  have h : ‖u‖^2 = ∫ x : Space, ‖u x‖^2 := by
    calc
      _ = (inner ℂ u u).re := (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
      _ = ∫ x : Space, (inner ℂ (u x) (u x)).re := (integral_re hi).symm
      _ = _ := integral_congr_ae (.of_forall fun x => inner_self_eq_norm_sq (𝕜 := ℂ) (u x))
  rw [h]
  exact ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp
    (Lp.memLp u)) (.of_forall fun _ => sq_nonneg _)

theorem measurable_fiberEnergy {T : ℝ} (hT : 0 < T) {f : ScalarField}
    (hf : Continuous f) (hc : HasCompactSupport f) : Measurable (fun q => fiberEnergy T q f) :=
  (((continuous_floquetAt hT hf hc).norm.pow 2).measurable.ennreal_ofReal).lintegral_prod_left'

theorem measurable_cellMass_transform {T : ℝ} (hT : 0 < T) {F : VectorField}
    (hF : ∀ i, Continuous (F i)) (hc : ∀ i, HasCompactSupport (F i)) :
    Measurable (fun q => cellMass T (periodicTransform T q F)) :=
  Finset.measurable_sum _ fun i _ => measurable_fiberEnergy hT (hF i) (hc i)

theorem field_energy_fibers {T : ℝ} (hT : 0 < T) {F : VectorField} {u : Maxwell.Field}
    (hF : ∀ i, Continuous (F i)) (hc : ∀ i, HasCompactSupport (F i))
    (hrep : IsFieldRep u F) :
    ENNReal.ofReal (‖u‖^2) = ∫⁻ q : BrillouinTorus, cellMass T (periodicTransform T q F) := by
  rw [PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  change _ = ∫⁻ q, ∑ i, fiberEnergy T q (F i)
  rw [lintegral_finset_sum _ (fun i _ => measurable_fiberEnergy hT (hF i) (hc i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [ofReal_L2_norm_sq, ← energy_eq_integral_fibers hT (hF i) (hc i)]
  apply lintegral_congr_ae
  filter_upwards [hrep i] with x hx
  rw [hx]


def testValues (φ : Fin 3 → Maxwell.Test) : VectorField := fun i x => φ i x

theorem testValues_rep (φ : Fin 3 → Maxwell.Test) : IsFieldRep (testField φ) (testValues φ) :=
  fun i => (φ i).coeFn_toLp 2 volume

theorem testCurl_rep (φ : Fin 3 → Maxwell.Test) : IsFieldRep (testCurl φ) (curl (testValues φ)) := by
  intro i
  let a := partialTest (i+1) (φ (i+2))
  let b := partialTest (i+2) (φ (i+1))
  have hall := (Lp.coeFn_sub (a.toLp 2 volume) (b.toLp 2 volume)).trans
    (Filter.EventuallyEq.sub (a.coeFn_toLp 2 volume) (b.coeFn_toLp 2 volume))
  change (⇑((a.toLp 2 volume) - (b.toLp 2 volume))) =ᵐ[volume] _
  apply hall.trans
  filter_upwards with x
  change partialTest (i+1) (φ (i+2)) x - partialTest (i+2) (φ (i+1)) x = _
  fin_cases i <;> rfl

/-- The magnetic and electric residuals have the same first-order expression,
with different scalar multipliers and the two input fields exchanged. -/
def pairDefect (a : ScalarField) (U V : VectorField) : VectorField :=
  fun i => curl U i - a * V i

private theorem pairDefect_rep (a : Maxwell.Space →ᵇ ℝ) (φ ψ : Fin 3 → Maxwell.Test) :
    IsFieldRep (testCurl φ - fieldMultiplier a (testField ψ))
      (pairDefect (fun x => (a x : ℂ)) (testValues φ) (testValues ψ)) := by
  intro i
  filter_upwards [Lp.coeFn_sub (testCurl φ i) (fieldMultiplier a (testField ψ) i),
    testCurl_rep φ i, fieldMultiplier_ae a (testField ψ) i, testValues_rep ψ i] with x h hφ ha hψ
  change ((testCurl φ i - fieldMultiplier a (testField ψ) i : Maxwell.ScalarL2) x) = _
  rw [h, Pi.sub_apply, hφ, ha, hψ]
  rfl

theorem multiplier_const_field (z : ℝ) (u : Maxwell.Field) :
    fieldMultiplier (BoundedContinuousFunction.const Maxwell.Space z) u = (z : ℂ) • u := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [fieldMultiplier_ae (BoundedContinuousFunction.const Maxwell.Space z) u i,
    Lp.coeFn_smul (z : ℂ) (u i)] with x ha hs
  exact ha.trans hs.symm

private theorem testDefect_continuous (a : ScalarField) (ha : Continuous a)
    (φ ψ : Fin 3 → Maxwell.Test) (i : Axis) :
    Continuous (pairDefect a (testValues φ) (testValues ψ) i) := by
  have hd (i j : Axis) : Continuous (partialD j (testValues φ i)) :=
    (contDiff_partialD j ((φ i).smooth 2)).continuous
  fin_cases i <;> exact ((hd _ _).sub (hd _ _)).sub (ha.mul (ψ _).continuous)

private theorem testDefect_compact (a : ScalarField) (φ ψ : Fin 3 → Maxwell.Test)
    (hφ : ∀ i, HasCompactSupport (φ i : Maxwell.Space → ℂ))
    (hψ : ∀ i, HasCompactSupport (ψ i : Maxwell.Space → ℂ)) (i : Axis) :
    HasCompactSupport (pairDefect a (testValues φ) (testValues ψ) i) := by
  have hd (i j : Axis) : HasCompactSupport (partialD j (testValues φ i)) :=
    (hφ i).fderiv_apply (𝕜 := ℝ) _
  fin_cases i <;> exact ((hd _ _).sub (hd _ _)).sub ((hψ _).mul_left)

theorem periodicTransform_reduced (T : ℝ) (k : Space) (F : VectorField) :
    periodicTransform T (reducedMomentum T k) F = fun i => floquetSeries T k (F i) :=
  funext fun i => floquetAt_reduced T k (F i)

private theorem periodicTransform_defect {T : ℝ} (hT : 0 < T) (k : Space)
    {a : ScalarField} (ha : Periodic T a) (φ ψ : Fin 3 → Maxwell.Test)
    (hφ : ∀ i, HasCompactSupport (φ i : Maxwell.Space → ℂ))
    (hψ : ∀ i, HasCompactSupport (ψ i : Maxwell.Space → ℂ)) :
    periodicTransform T (reducedMomentum T k) (pairDefect a (testValues φ) (testValues ψ)) =
      pairDefect a (periodicTransform T (reducedMomentum T k) (testValues φ))
        (periodicTransform T (reducedMomentum T k) (testValues ψ)) := by
  have hc (i : Axis) : HasCompactSupport (curl (testValues φ) i) := by
    have hd (i j : Axis) : HasCompactSupport (partialD j (testValues φ i)) := (hφ i).fderiv_apply (𝕜 := ℝ) _
    fin_cases i <;> exact (hd _ _).sub (hd _ _)
  funext i
  simp only [periodicTransform_reduced, pairDefect]
  rw [curl_floquetSeries hT k (testValues φ) (fun i => (φ i).differentiable) hφ,
    floquetSeries_sub hT k (g := a * testValues ψ i) (hc i) ((hψ i).mul_left), floquetSeries_periodic_mul _ _ ha]


/-- A bound on a single period cell, uniform in the real quasimomentum. The
test fields carry the physical Bloch phase. No divergence condition is imposed. -/
def UniformPairEstimate (T : ℝ) (ε : Maxwell.Space → ℝ) (z : ℝ) (C : ℝ≥0) : Prop :=
  ∀ (k : Space) (U V : VectorField), (∀ i, ContDiff ℝ ∞ (U i)) →
    (∀ i, ContDiff ℝ ∞ (V i)) → (∀ i, Quasiperiodic T k (U i)) →
    (∀ i, Quasiperiodic T k (V i)) →
    cellMass T U ≤ (C : ℝ≥0∞)^2 *
      (cellMass T (pairDefect (fun x => (ε x : ℂ)) U V) +
        cellMass T (pairDefect (fun _ => (z : ℂ)) V U))

/-- On compact smooth test pairs, the physical resolvent estimate follows
from the uniform Bloch-cell estimate, with the same constant. -/
theorem compact_pair_bound_of_cell_estimate {T : ℝ} (hT : 0 < T) (ε : Maxwell.Space →ᵇ ℝ)
    (hper : Periodic T (fun x => (ε x : ℂ))) (z : ℝ) (C : ℝ≥0)
    (hb : UniformPairEstimate T ε z C) (φ ψ : Fin 3 → Maxwell.Test)
    (hφ : ∀ i, HasCompactSupport (φ i : Maxwell.Space → ℂ))
    (hψ : ∀ i, HasCompactSupport (ψ i : Maxwell.Space → ℂ)) :
    ‖testField φ‖ ≤ (C : ℝ) * (‖testCurl φ - fieldMultiplier ε (testField ψ)‖ +
      ‖testCurl ψ - (z : ℂ) • testField φ‖) := by
  let U := testValues φ
  let V := testValues ψ
  let A := pairDefect (fun x => (ε x : ℂ)) U V
  let B := pairDefect (fun _ => (z : ℂ)) V U
  let F := testCurl φ - fieldMultiplier ε (testField ψ)
  let G := testCurl ψ - (z : ℂ) • testField φ
  let E (W : VectorField) (q : BrillouinTorus) := cellMass T (periodicTransform T q W)
  have hA (i : Axis) : Continuous (A i) :=
    testDefect_continuous _ (Complex.continuous_ofReal.comp ε.continuous) _ _ i
  have hB (i : Axis) : Continuous (B i) := testDefect_continuous _ continuous_const _ _ i
  have cA := testDefect_compact (fun x => (ε x : ℂ)) _ _ hφ hψ
  have cB := testDefect_compact (fun _ => (z : ℂ)) _ _ hψ hφ
  have hG : IsFieldRep G B := by
    have e := pairDefect_rep (BoundedContinuousFunction.const Maxwell.Space z) ψ φ
    rw [multiplier_const_field] at e
    exact e
  have hU : ENNReal.ofReal (‖testField φ‖^2) = ∫⁻ q, E U q :=
    field_energy_fibers hT (fun i => (φ i).continuous) hφ (testValues_rep φ)
  have hF : ENNReal.ofReal (‖F‖^2) = ∫⁻ q, E A q :=
    field_energy_fibers hT hA cA (pairDefect_rep ε φ ψ)
  have hG' : ENNReal.ofReal (‖G‖^2) = ∫⁻ q, E B q := field_energy_fibers hT hB cB hG
  have hpoint (q : BrillouinTorus) : E U q ≤ (C : ℝ≥0∞)^2 * (E A q + E B q) := by
    obtain ⟨k, rfl⟩ := reducedMomentum_surjective hT q
    have hsm (τ : Fin 3 → Maxwell.Test) (hτ : ∀ i, HasCompactSupport (τ i : Maxwell.Space → ℂ))
        (i : Axis) : ContDiff ℝ ∞ (periodicTransform T (reducedMomentum T k) (testValues τ) i) := by
      rw [periodicTransform_reduced]
      exact contDiff_floquetSeries hT k ((τ i).smooth ⊤) (hτ i)
    have hq (W : VectorField) (i : Axis) :
        Quasiperiodic T k (periodicTransform T (reducedMomentum T k) W i) := by
      rw [periodicTransform_reduced]
      exact quasiperiodic_floquetSeries _ _ _
    dsimp only [E, A, B, U, V]
    rw [periodicTransform_defect hT k hper φ ψ hφ hψ,
      periodicTransform_defect hT k (a := fun _ => (z : ℂ)) (fun _ _ => rfl) ψ φ hψ hφ]
    exact hb k _ _ (hsm φ hφ) (hsm ψ hψ) (hq _) (hq _)
  have hinter : ENNReal.ofReal (‖testField φ‖^2) ≤
      (C : ℝ≥0∞)^2 * (ENNReal.ofReal (‖F‖^2) + ENNReal.ofReal (‖G‖^2)) := by
    rw [hU, hF, hG']
    calc
      _ ≤ ∫⁻ q, (C : ℝ≥0∞)^2 * (E A q + E B q) := lintegral_mono hpoint
      _ = _ := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left
          (measurable_cellMass_transform hT hA cA)]
  have hsq : ‖testField φ‖^2 ≤ (C : ℝ)^2 * (‖F‖^2 + ‖G‖^2) := by
    have h := ENNReal.toReal_mono (by finiteness) hinter
    simpa [ENNReal.toReal_add, ENNReal.toReal_ofReal, sq_nonneg] using h
  change ‖testField φ‖ ≤ (C : ℝ) * (‖F‖ + ‖G‖)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact hsq.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (norm_nonneg F) (norm_nonneg G)]) (sq_nonneg _))

/-- A uniform first-order bound for smooth Bloch pairs excludes an energy
from the actual whole-space spectrum of a continuous periodic dielectric. -/
theorem realResolvent_of_uniform_cell_estimate {T : ℝ} (hT : 0 < T)
    (ε : Maxwell.Space →ᵇ ℝ) {m : ℝ} (hm : 0 < m) (hε : ∀ x, m ≤ ε x)
    (hper : Periodic T (fun x => (ε x : ℂ))) (z : ℝ) (C : ℝ≥0)
    (hb : UniformPairEstimate T ε z C) : RealResolvent ε z :=
  realResolvent_of_compact_pair_estimate ε hm hε z C C.property
    (compact_pair_bound_of_cell_estimate hT ε hper z C hb)

end Maxwell.Bloch
