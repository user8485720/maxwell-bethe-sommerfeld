import MaxwellND.FloquetCell
import MaxwellND.FloquetForms
import MaxwellND.CompactCore

/-! Uniform estimates for smooth quasiperiodic one-form/two-form pairs imply
a resolvent estimate for the actual whole-space magnetic graph. -/
noncomputable section
namespace MaxwellND.Floquet
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal ContDiff BoundedContinuousFunction
variable {n : ℕ}
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def electricDefect (a : ScalarField n) (B : (Fin n × Fin n) → ScalarField n)
    (E : Fin n → ScalarField n) (j : Fin n) : ScalarField n :=
  codifferential (fun i l => B (i,l)) j - a * E j

def magneticDefect (z : ℝ) (B : (Fin n × Fin n) → ScalarField n)
    (E : Fin n → ScalarField n) (ij : Fin n × Fin n) : ScalarField n :=
  exterior E ij.1 ij.2 - (fun _ => (z : ℂ)) * B ij

/-- An estimate on both first-order residuals over a compact box of momenta. -/
def UniformPairEstimate (T : ℝ) (ε : Space n → ℝ) (z : ℝ) (C : ℝ≥0) : Prop :=
  ∀ k ∈ momentumBox T, ∀ (B : (Fin n × Fin n) → ScalarField n) (E : Fin n → ScalarField n),
    (∀ i j, B (i,j) = -B (j,i)) →
    (∀ i, ContDiff ℝ ∞ (B i)) → (∀ i, ContDiff ℝ ∞ (E i)) →
    (∀ i, Quasiperiodic T k (B i)) → (∀ i, Quasiperiodic T k (E i)) →
    cellMass T B ≤ (C : ℝ≥0∞)^2 *
      (cellMass T (electricDefect (fun x => (ε x : ℂ)) B E) + cellMass T (magneticDefect z B E))

private def values {ι : Type*} (φ : ι → Test n) (i : ι) : ScalarField n := φ i

private theorem repCodifferential (ψ : TwoFormTest n) (l : Fin n) :
    ⇑(testCodifferential ψ l) =ᵐ[volume] codifferential (fun i j => values ψ (i,j)) l := by
  let s : Test n := -∑ j, partialTest j (ψ (j,l))
  have heq : testCodifferential ψ l = s.toLp 2 volume := by
    change -(∑ j, (partialTest j (ψ (j,l))).toLp 2 volume) =
      SchwartzMap.toLpCLM ℝ ℂ 2 volume (-∑ j, partialTest j (ψ (j,l)))
    rw [map_neg, map_sum]
    rfl
  rw [heq]
  apply (s.coeFn_toLp 2 volume).trans
  filter_upwards with x
  change (-∑ j, partialTest j (ψ (j,l))) x =
    -(∑ j, partialD j (values ψ (j,l))) x
  simp only [SchwartzMap.neg_apply, SchwartzMap.sum_apply, Finset.sum_apply]
  rfl

private theorem repExterior (φ : OneFormTest n) (ij : Fin n × Fin n) :
    ⇑(testExterior φ ij) =ᵐ[volume] exterior (values φ) ij.1 ij.2 := by
  let a := partialTest ij.1 (φ ij.2)
  let b := partialTest ij.2 (φ ij.1)
  exact (Lp.coeFn_sub (a.toLp 2 volume) (b.toLp 2 volume)).trans
    ((a.coeFn_toLp 2 volume).sub (b.coeFn_toLp 2 volume))

private theorem dtest (i : Fin n) (f : Test n) :
    partialD i (f : ScalarField n) = (partialTest i f : ScalarField n) := rfl

theorem compact_pair_bound_of_cell_estimate {T : ℝ} (hT : 0 < T) (ε : Space n →ᵇ ℝ)
    (hper : Periodic T (fun x => (ε x : ℂ))) (z : ℝ) (C : ℝ≥0)
    (hb : UniformPairEstimate T ε z C) (ψ : TwoFormTest n) (φ : OneFormTest n)
    (hAlt : AlternatingTest ψ) (hψ : ∀ i, HasCompactSupport (ψ i : ScalarField n))
    (hφ : ∀ i, HasCompactSupport (φ i : ScalarField n)) :
    ‖testTwoForm ψ‖ ≤ (C : ℝ) * (‖testCodifferential ψ - fieldMultiplier ε (testOneForm φ)‖ +
      ‖testExterior φ - (z : ℂ) • testTwoForm ψ‖) := by
  let a : ScalarField n := fun x => (ε x : ℂ)
  let B := values ψ
  let E := values φ
  let u := electricDefect a B E
  let v := magneticDefect z B E
  have hδc (j : Fin n) : Continuous (codifferential (fun i l => B (i,l)) j) := by
    unfold codifferential
    apply Continuous.neg
    change Continuous (∑ i, (partialD i (B (i,j))))
    have hfun : (∑ i, partialD i (B (i,j))) =
        (fun x => ∑ i, (partialTest i (ψ (i,j))) x) := by
      funext x
      rw [Finset.sum_apply]
      rfl
    rw [hfun]
    exact continuous_finset_sum Finset.univ fun i _ => (partialTest i (ψ (i,j))).continuous
  have hδs (j : Fin n) : HasCompactSupport (codifferential (fun i l => B (i,l)) j) :=
    (compactSupport_sum _ (fun i => (hψ (i,j)).fderiv_apply (𝕜 := ℝ) (axisVector i))).neg
  have hds (ij : Fin n × Fin n) : HasCompactSupport (exterior E ij.1 ij.2) :=
    ((hφ ij.2).fderiv_apply (𝕜 := ℝ) (axisVector ij.1)).sub
      ((hφ ij.1).fderiv_apply (𝕜 := ℝ) (axisVector ij.2))
  have hu (j : Fin n) : Continuous (u j) :=
    (hδc j).sub ((Complex.continuous_ofReal.comp ε.continuous).mul (φ j).continuous)
  have hv (ij : Fin n × Fin n) : Continuous (v ij) :=
    ((partialTest ij.1 (φ ij.2)).continuous.sub (partialTest ij.2 (φ ij.1)).continuous).sub
      (continuous_const.mul (ψ ij).continuous)
  apply integrated_pair_bound hT C B u v _ _ _ (fun i => (ψ i).continuous) hψ hu
    (fun j => (hδs j).sub (hφ j).mul_left) hv (fun ij => (hds ij).sub (hψ ij).mul_left)
    (fun i => (ψ i).coeFn_toLp 2 volume)
  · intro j
    filter_upwards [Lp.coeFn_sub (testCodifferential ψ j) (fieldMultiplier ε (testOneForm φ) j),
      repCodifferential ψ j, fieldMultiplier_ae ε (testOneForm φ) j, (φ j).coeFn_toLp 2 volume] with x h hδ hM he
    change (testCodifferential ψ j - fieldMultiplier ε (testOneForm φ) j : ScalarL2 n) x = _
    rw [h, Pi.sub_apply, hδ, hM]
    change _ - (ε x : ℂ) * ((φ j).toLp 2 volume x) = _
    rw [he]
    rfl
  · intro ij
    filter_upwards [Lp.coeFn_sub (testExterior φ ij) ((z : ℂ) • testTwoForm ψ ij),
      repExterior φ ij, Lp.coeFn_smul (z : ℂ) (testTwoForm ψ ij), (ψ ij).coeFn_toLp 2 volume] with x h hd hs hψx
    change ((testExterior φ ij - (z : ℂ) • testTwoForm ψ ij : ScalarL2 n) x) = _
    rw [h, Pi.sub_apply, hd, hs]
    change _ - (z : ℂ) * ((ψ ij).toLp 2 volume x) = _
    rw [hψx]
    rfl
  · intro q
    obtain ⟨k₀, rfl⟩ := reducedMomentum_surjective hT q
    obtain ⟨k, hk, heq⟩ := exists_momentumBox_rep hT k₀
    rw [← heq]
    let Bk := fun i => floquetSeries T k (B i)
    let Ek := fun i => floquetSeries T k (E i)
    have htrans {ι : Type} (F : ι → ScalarField n) :
        periodicTransform T (reducedMomentum T k) F = fun i => floquetSeries T k (F i) :=
      funext fun i => floquetAt_reduced T k (F i)
    have hu' : periodicTransform T (reducedMomentum T k) u = electricDefect a Bk Ek := by
      rw [htrans u]
      funext j
      change floquetSeries T k (codifferential (fun i l => B (i,l)) j - a * E j) = _
      rw [floquetSeries_sub hT k (g := a * E j) (hδs j) (hφ j).mul_left, floquetSeries_periodic_mul T k (b := a) hper,
        ← codifferential_floquetSeries hT k (fun i l => B (i,l)) (fun i l => (ψ (i,l)).differentiable) (fun i l => hψ (i,l))]
      rfl
    have hv' : periodicTransform T (reducedMomentum T k) v = magneticDefect z Bk Ek := by
      rw [htrans v]
      funext ij
      change floquetSeries T k (exterior E ij.1 ij.2 - (fun _ => (z : ℂ)) * B ij) = _
      rw [floquetSeries_sub hT k (g := (fun _ => (z : ℂ)) * B ij) (hds ij) (hψ ij).mul_left,
        floquetSeries_periodic_mul T k (b := fun _ => (z : ℂ)) (fun _ _ => rfl),
        ← exterior_floquetSeries hT k E (fun i => (φ i).differentiable) hφ]
      rfl
    rw [hu', hv', htrans B]
    apply hb k hk Bk Ek
    · intro i j
      change floquetSeries T k (values ψ (i,j)) = -floquetSeries T k (values ψ (j,i))
      rw [← floquetSeries_neg]
      exact congrArg (floquetSeries T k) (congrArg (fun p : Test n => (p : ScalarField n)) (hAlt i j))
    · exact fun ij => contDiff_floquetSeries hT k ((ψ ij).smooth ⊤) (hψ ij)
    · exact fun i => contDiff_floquetSeries hT k ((φ i).smooth ⊤) (hφ i)
    · exact fun ij => quasiperiodic_floquetSeries T k (B ij)
    · exact fun i => quasiperiodic_floquetSeries T k (E i)

theorem realResolvent_of_uniform_cell_estimate {T : ℝ} (hT : 0 < T) (ε : Space n →ᵇ ℝ)
    {m : ℝ} (hm : 0 < m) (hε : ∀ x, m ≤ ε x) (hper : Periodic T (fun x => (ε x : ℂ)))
    (z : ℝ) (C : ℝ≥0) (hb : UniformPairEstimate T ε z C) : RealResolvent ε z :=
  realResolvent_of_compact_pair_estimate ε hm hε z C C.property
    (compact_pair_bound_of_cell_estimate hT ε hper z C hb)
end MaxwellND.Floquet
