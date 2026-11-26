import MaxwellND.Floquet
import MaxwellND.Multiplier

/-! Integration of a two-residual Maxwell estimate over the Brillouin torus. -/
noncomputable section
namespace MaxwellND.Floquet
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal ContDiff BoundedContinuousFunction
variable {dim : ℕ} {ι : Type*} [Fintype ι]
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The closed reciprocal fundamental box, in physical wave numbers. -/
def momentumBox (T : ℝ) : Set (Space dim) := Icc 0 (fun _ => 2 * Real.pi / T)

theorem isCompact_momentumBox (T : ℝ) : IsCompact (momentumBox (dim := dim) T) := isCompact_Icc

theorem exists_momentumBox_rep {T : ℝ} (hT : 0 < T) (k : (Space dim)) :
    ∃ l ∈ momentumBox T, reducedMomentum T l = reducedMomentum T k := by
  let r (i : (Fin dim)) := Int.fract (T * k i / (2 * Real.pi))
  let l (i : (Fin dim)) := (2 * Real.pi / T) * r i
  have hpos : 0 ≤ 2 * Real.pi / T := by positivity
  refine ⟨l, ⟨fun i => mul_nonneg hpos (Int.fract_nonneg _), fun i => ?_⟩, ?_⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left (Int.fract_lt_one _).le hpos
  · funext i
    change ((T * ((2 * Real.pi / T) * r i) / (2 * Real.pi) : ℝ) : UnitAddCircle) = _
    rw [show T * ((2 * Real.pi / T) * r i) / (2 * Real.pi) = r i by field_simp]
    exact AddCircle.coe_fract _

theorem quasiperiodic_congr_reduced {T : ℝ} {k l : (Space dim)}
    (h : reducedMomentum T k = reducedMomentum T l) (f : (ScalarField dim)) :
    Quasiperiodic T k f ↔ Quasiperiodic T l f := by
  have e (n : (Lattice dim)) : phase k (latticeVector T n) = phase l (latticeVector T n) := by
    rw [← lattice_character, ← lattice_character, h]
  simp only [Quasiperiodic, e]

theorem reducedMomentum_surjective {T : ℝ} (hT : 0 < T) : Function.Surjective (reducedMomentum (dim := dim) T) := by
  intro q
  have hex (j : (Fin dim)) : ∃ r : ℝ, (r : UnitAddCircle) = q j :=
    QuotientAddGroup.mk_surjective (q j)
  choose r hr using hex
  refine ⟨fun j => (2 * Real.pi * r j) / T, ?_⟩
  funext j
  simp only [reducedMomentum]
  rw [show T * (2 * Real.pi * r j / T) / (2 * Real.pi) = r j by field_simp]
  exact hr j

/-- Squared vector field norm on one physical period cell. -/
def cellMass (T : ℝ) (F : (ι → ScalarField dim)) : ℝ≥0∞ :=
  ∑ i, ∫⁻ x in cellAt T 0, ENNReal.ofReal (‖F i x‖ ^ 2)

def periodicTransform (T : ℝ) (q : (BrillouinTorus dim)) (F : (ι → ScalarField dim)) : (ι → ScalarField dim) :=
  fun i => floquetAt T q (F i)

/-- Relates the chosen physical representatives to the ambient Hilbert space. -/
def IsFieldRep (u : (PiLp 2 (fun _ : ι => ScalarL2 dim))) (F : (ι → ScalarField dim)) : Prop :=
  ∀ i, ⇑(u i) =ᵐ[volume] F i

theorem ofReal_L2_norm_sq (u : (ScalarL2 dim)) :
    ENNReal.ofReal (‖u‖ ^ 2) = ∫⁻ x : (Space dim), ENNReal.ofReal (‖u x‖ ^ 2) := by
  have hi := L2.integrable_inner (𝕜 := ℂ) u u
  have h : ‖u‖^2 = ∫ x : (Space dim), ‖u x‖^2 := by
    calc
      _ = (inner ℂ u u).re := (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
      _ = ∫ x : (Space dim), (inner ℂ (u x) (u x)).re := (integral_re hi).symm
      _ = _ := integral_congr_ae (.of_forall fun x => inner_self_eq_norm_sq (𝕜 := ℂ) (u x))
  rw [h]
  exact ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp
    (Lp.memLp u)) (.of_forall fun _ => sq_nonneg _)

theorem measurable_fiberEnergy {T : ℝ} (hT : 0 < T) {f : (ScalarField dim)}
    (hf : Continuous f) (hc : HasCompactSupport f) : Measurable (fun q => fiberEnergy T q f) :=
  (((continuous_floquetAt hT hf hc).norm.pow 2).measurable.ennreal_ofReal).lintegral_prod_left'

theorem measurable_cellMass_transform {T : ℝ} (hT : 0 < T) {F : (ι → ScalarField dim)}
    (hF : ∀ i, Continuous (F i)) (hc : ∀ i, HasCompactSupport (F i)) :
    Measurable (fun q => cellMass T (periodicTransform T q F)) :=
  Finset.measurable_sum _ fun i _ => measurable_fiberEnergy hT (hF i) (hc i)

theorem field_energy_fibers {T : ℝ} (hT : 0 < T) {F : (ι → ScalarField dim)} {u : (PiLp 2 (fun _ : ι => ScalarL2 dim))}
    (hF : ∀ i, Continuous (F i)) (hc : ∀ i, HasCompactSupport (F i))
    (hrep : IsFieldRep u F) :
    ENNReal.ofReal (‖u‖^2) = ∫⁻ q : (BrillouinTorus dim), cellMass T (periodicTransform T q F) := by
  rw [PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  change _ = ∫⁻ q, ∑ i, fiberEnergy T q (F i)
  rw [lintegral_finset_sum _ (fun i _ => measurable_fiberEnergy hT (hF i) (hc i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [ofReal_L2_norm_sq, ← energy_eq_integral_fibers hT (hF i) (hc i)]
  apply lintegral_congr_ae
  filter_upwards [hrep i] with x hx
  rw [hx]



/-- Integrating a uniform two-residual estimate controls the ambient Hilbert norm.
The input and the residuals can have different numbers of components. -/
theorem integrated_pair_bound {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {T : ℝ} (hT : 0 < T) (C : ℝ≥0)
    (U : α → ScalarField dim) (A : β → ScalarField dim) (B : γ → ScalarField dim)
    (u : PiLp 2 (fun _ : α => ScalarL2 dim)) (a : PiLp 2 (fun _ : β => ScalarL2 dim))
    (b : PiLp 2 (fun _ : γ => ScalarL2 dim))
    (hu : ∀ i, Continuous (U i)) (hu' : ∀ i, HasCompactSupport (U i))
    (ha : ∀ i, Continuous (A i)) (ha' : ∀ i, HasCompactSupport (A i))
    (hb : ∀ i, Continuous (B i)) (hb' : ∀ i, HasCompactSupport (B i))
    (hru : IsFieldRep u U) (hra : IsFieldRep a A) (hrb : IsFieldRep b B)
    (hpoint : ∀ q : BrillouinTorus dim, cellMass T (periodicTransform T q U) ≤
        (C : ℝ≥0∞)^2 * (cellMass T (periodicTransform T q A) + cellMass T (periodicTransform T q B))) :
    ‖u‖ ≤ (C : ℝ) * (‖a‖ + ‖b‖) := by
  have hinter : ENNReal.ofReal (‖u‖^2) ≤
      (C : ℝ≥0∞)^2 * (ENNReal.ofReal (‖a‖^2) + ENNReal.ofReal (‖b‖^2)) := by
    rw [field_energy_fibers hT hu hu' hru, field_energy_fibers hT ha ha' hra,
      field_energy_fibers hT hb hb' hrb]
    calc
      _ ≤ ∫⁻ q, (C : ℝ≥0∞)^2 * (cellMass T (periodicTransform T q A) +
          cellMass T (periodicTransform T q B)) := lintegral_mono hpoint
      _ = _ := by rw [lintegral_const_mul' _ _ (by finiteness),
                      lintegral_add_left (measurable_cellMass_transform hT ha ha')]
  have h := ENNReal.toReal_mono (by finiteness) hinter
  have hsq : ‖u‖^2 ≤ (C : ℝ)^2 * (‖a‖^2 + ‖b‖^2) := by
    simpa [ENNReal.toReal_add, ENNReal.toReal_ofReal, sq_nonneg] using h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact hsq.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)]) (sq_nonneg _))

end MaxwellND.Floquet
