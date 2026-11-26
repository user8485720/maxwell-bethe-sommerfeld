import Maxwell.BlochAxialSpace
import Maxwell.Bloch

/-! # Character of a smooth physical Bloch field on the lattice generators -/
noncomputable section
namespace Maxwell.Separation.Smooth
open scoped ContDiff

def coordinateCharacter (P : ℝ) (k : X) (i : Axis) : ℂ :=
  Bloch.phase k (Bloch.latticeVector P (Pi.single i 1))

theorem latticeVector_axis (P : ℝ) (i : Axis) :
    Bloch.latticeVector P (Pi.single i 1) = P • dir i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [Bloch.latticeVector, dir]
  · simp [Bloch.latticeVector, dir, Pi.single_eq_of_ne h]

theorem coordinateCharacter_eq (P : ℝ) (k : X) (i : Axis) :
    coordinateCharacter P k i = Complex.exp (((P * k i : ℝ) : ℂ) * Complex.I) := by
  rw [coordinateCharacter, latticeVector_axis, Bloch.phase, map_smul,
    show dir i = Bloch.axisVector i from rfl, Bloch.exponent_axisVector]
  congr 1
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

theorem coordinateCharacter_unit (P : ℝ) (k : X) (i : Axis) :
    star (coordinateCharacter P k i) * coordinateCharacter P k i = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    coordinateCharacter, Bloch.norm_phase]
  norm_num

/-- Periodicity on the three generators is equivalent to periodicity on all lattice
translations, including lattice points with negative coordinates. -/
theorem periodic_of_axis {P : ℝ} {f : X → ℂ}
    (hf : ∀ i, Function.Periodic f (P • dir i)) : Bloch.Periodic P f := by
  intro n
  have h := (((hf 0).zsmul (n 0)).add_period ((hf 1).zsmul (n 1))).add_period ((hf 2).zsmul (n 2))
  have he : Bloch.latticeVector P n = n 0 • (P • dir 0) + n 1 • (P • dir 1) +
      n 2 • (P • dir 2) := by
    funext j
    fin_cases j <;> simp [Bloch.latticeVector, dir, zsmul_eq_mul, mul_comm]
  rw [he]
  exact h

theorem mem_blochSpace_coordinateCharacter_iff {P : ℝ} {k : X} {g : A} :
    g ∈ blochSpace P (coordinateCharacter P k) ↔ Bloch.Quasiperiodic P k g.val := by
  constructor
  · intro hg
    rw [← Bloch.gauge_ungauge k g.val]
    apply (Bloch.quasiperiodic_gauge_iff P k _).mpr
    apply periodic_of_axis
    intro i x
    simp only [Bloch.ungauge, hg i, Bloch.phase_add, coordinateCharacter, latticeVector_axis]
    field_simp
  · intro hg i x
    simpa only [coordinateCharacter, latticeVector_axis] using hg (Pi.single i 1) x

theorem contDiff_ungauge (k : X) (g : A) : ContDiff ℝ ∞ (Bloch.ungauge k g.val) := by
  simpa only [Bloch.ungauge, div_eq_mul_inv] using
    (smooth g).mul ((Bloch.contDiff_phase k).inv (Bloch.phase_ne_zero k))

theorem ungauge_partialDer {k : X} (g : A) (i : Axis) :
    Bloch.ungauge k (partialDer i g).val = Bloch.covD k i (Bloch.ungauge k g.val) := by
  apply (Bloch.gauge_injective k)
  rw [Bloch.gauge_ungauge, ← Bloch.partialD_gauge k i ((contDiff_ungauge k g).differentiable (by simp)),
    Bloch.gauge_ungauge]
  rfl

end Maxwell.Separation.Smooth
