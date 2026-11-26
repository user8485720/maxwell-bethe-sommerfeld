import Maxwell.CellExclusion

/-! # Compact representatives of physical Bloch momenta -/

noncomputable section
namespace Maxwell.Bloch
open Set
open scoped ENNReal NNReal ContDiff

/-- The closed reciprocal fundamental box, in physical wave numbers. -/
def momentumBox (T : ℝ) : Set Space := Icc 0 (fun _ => 2 * Real.pi / T)

theorem isCompact_momentumBox (T : ℝ) : IsCompact (momentumBox T) := isCompact_Icc

theorem exists_momentumBox_rep {T : ℝ} (hT : 0 < T) (k : Space) :
    ∃ l ∈ momentumBox T, reducedMomentum T l = reducedMomentum T k := by
  let r (i : Axis) := Int.fract (T * k i / (2 * Real.pi))
  let l (i : Axis) := (2 * Real.pi / T) * r i
  have hpos : 0 ≤ 2 * Real.pi / T := by positivity
  refine ⟨l, ⟨fun i => mul_nonneg hpos (Int.fract_nonneg _), fun i => ?_⟩, ?_⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left (Int.fract_lt_one _).le hpos
  · funext i
    change ((T * ((2 * Real.pi / T) * r i) / (2 * Real.pi) : ℝ) : UnitAddCircle) = _
    rw [show T * ((2 * Real.pi / T) * r i) / (2 * Real.pi) = r i by field_simp]
    exact AddCircle.coe_fract _

theorem quasiperiodic_congr_reduced {T : ℝ} {k l : Space}
    (h : reducedMomentum T k = reducedMomentum T l) (f : ScalarField) :
    Quasiperiodic T k f ↔ Quasiperiodic T l f := by
  have e (n : Lattice) : phase k (latticeVector T n) = phase l (latticeVector T n) := by
    rw [← lattice_character, ← lattice_character, h]
  simp only [Quasiperiodic, e]

/-- A common estimate on the closed reciprocal box covers every physical Bloch phase. -/
theorem uniformPairEstimate_of_momentumBox {T : ℝ} (hT : 0 < T)
    (ε : Maxwell.Space → ℝ) (z : ℝ) (C : ℝ≥0)
    (h : ∀ k ∈ momentumBox T, ∀ U V : VectorField,
      (∀ i, ContDiff ℝ ∞ (U i)) → (∀ i, ContDiff ℝ ∞ (V i)) →
      (∀ i, Quasiperiodic T k (U i)) → (∀ i, Quasiperiodic T k (V i)) →
      cellMass T U ≤ (C : ℝ≥0∞)^2 *
        (cellMass T (pairDefect (fun x => (ε x : ℂ)) U V) +
         cellMass T (pairDefect (fun _ => (z : ℂ)) V U))) :
    UniformPairEstimate T ε z C := by
  intro k U V hU hV qU qV
  obtain ⟨l, hl, he⟩ := exists_momentumBox_rep hT k
  exact h l hl U V hU hV (fun i => (quasiperiodic_congr_reduced he _).mpr (qU i))
    (fun i => (quasiperiodic_congr_reduced he _).mpr (qV i))

end Maxwell.Bloch
