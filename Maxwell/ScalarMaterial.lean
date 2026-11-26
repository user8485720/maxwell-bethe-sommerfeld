import Maxwell.ScalarTransfer
import Maxwell.CellMaterial

/-! # The smooth scalar sequence attached to a weak diagonal tensor -/

noncomputable section
namespace Maxwell.ScalarTransfer
open scoped BoundedContinuousFunction ContDiff
variable {v : ℝ}

theorem weak_diagonal_range (hv : 0 < v) (hv' : v ≤ 1 / 100)
    (b : Fin 3 → Space →ᵇ ℝ) (hb : ∀ i x, |b i x - 1| ≤ 3 * v) (i : Fin 3) (x : Space) :
    0 < b i x ∧ b i x < 1 + 6 * v := by
  obtain ⟨lo, hi⟩ := abs_le.mp (hb i x)
  exact ⟨by linarith, by linarith⟩

/-- The microfrequency is indexed by n+1 so every coefficient uses a
positive integer scale. -/
def scalarMaterial (hv : 0 < v) (hv' : v ≤ 1 / 100) (b : Fin 3 → Space →ᵇ ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (b i : Space → ℝ)) (hb : ∀ i x, |b i x - 1| ≤ 3 * v)
    (n : ℕ) : Space →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (scalar (1+6*v) (fun i => b i) (n+1))
    (scalar_smooth (by positivity) (fun i => b i) hs (weak_diagonal_range hv hv' b hb) (n+1)).continuous
    4 (fun x => by
      obtain ⟨⟨hl, hu⟩, _⟩ := scalar_range_contrast hv hv' (fun i => b i) hb (n+1) x
      rwa [Real.norm_of_nonneg (by linarith)])

theorem scalarMaterial_bounds (hv : 0 < v) (hv' : v ≤ 1/100) (b : Fin 3 → Space →ᵇ ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (b i : Space → ℝ)) (hb : ∀ i x, |b i x - 1| ≤ 3*v) (n : ℕ) (x : Space) :
    (1/8 ≤ scalarMaterial hv hv' b hs hb n x ∧ scalarMaterial hv hv' b hs hb n x ≤ 4) ∧
      |scalarMaterial hv hv' b hs hb n x - 1| < 32 * Real.sqrt v :=
  scalar_range_contrast hv hv' (fun i => b i) hb (n+1) x

theorem scalarMaterial_smooth (hv : 0 < v) (hv' : v ≤ 1/100) (b : Fin 3 → Space →ᵇ ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (b i : Space → ℝ)) (hb : ∀ i x, |b i x - 1| ≤ 3*v) (n : ℕ) :
    ContDiff ℝ ∞ (scalarMaterial hv hv' b hs hb n : Space → ℝ) :=
  scalar_smooth (by positivity) (fun i => b i) hs (weak_diagonal_range hv hv' b hb) (n+1)

theorem scalarMaterial_periodic {P : ℕ} (hv : 0 < v) (hv' : v ≤ 1/100) (b : Fin 3 → Space →ᵇ ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (b i : Space → ℝ)) (hb : ∀ i x, |b i x - 1| ≤ 3*v)
    (hp : ∀ i, Bloch.Periodic P (fun x => (b i x : ℂ))) (n : ℕ) :
    Bloch.Periodic P (fun x => (scalarMaterial hv hv' b hs hb n x : ℂ)) := by
  intro j x
  have eq : (fun i => (((P : ℤ) * j i : ℤ) : ℝ)) = Bloch.latticeVector P j := by
    ext i
    simp [Bloch.latticeVector]
  have h (i : Fin 3) : Function.Periodic (b i : Space → ℝ) (fun s => (((P : ℤ) * j s : ℤ) : ℝ)) := by
    rw [eq]
    intro y
    exact Complex.ofReal_injective (hp i j y)
  exact congrArg Complex.ofReal (by
    simpa only [eq] using (scalar_periodic (1+6*v) (fun i => b i) (n+1) (fun s => (P : ℤ)* j s) h x))

end Maxwell.ScalarTransfer
