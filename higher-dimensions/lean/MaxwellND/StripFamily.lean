import MaxwellND.SmoothComposite
import MaxwellND.Smoothing
import MaxwellND.FloquetCell
import MaxwellND.Insertion

/-! Cell frequencies of a sharp, periodically compressed strip insertion. -/
noncomputable section
namespace MaxwellND
open Filter MeasureTheory Set SmoothComposite
open scoped BoundedContinuousFunction ContDiff Topology InnerProductSpace
local instance stripFamilyCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
variable {n : ℕ}

/-- The geometric and material data of a strip insertion. The bounds are common
to every compression and to the smooth approximants. -/
structure StripFamily (b : Space n →ᵇ ℝ) (t : ℝ) where
  seed : Space n →ᵇ ℝ
  width : ℕ → ℝ
  lower : ℝ
  upper : ℝ
  width_pos : ∀ N, 0 < width N
  width_le : ∀ N, width N ≤ 1/2
  lower_pos : 0 < lower
  periodic : Maxwell.InvariantUnder latticeTranslate seed
  smooth : ContDiff ℝ ∞ (seed : Space n → ℝ)
  background_bounds : ∀ x, b x ∈ Icc lower upper
  seed_bounds : ∀ x, seed x ∈ Icc lower upper
  flat : ∀ N, ∀ x ∈ stripe (width N), b x = 1
  contrast : ∀ x, |seed x - 1| ≤ t

namespace StripFamily
variable {b : Space n →ᵇ ℝ} {t : ℝ} (s : StripFamily b t)
  (hb : SmoothCollar b)

def coefficient (N : ℕ) : Cell.Torus n → ℝ :=
  piecewiseCompositeOnTorus (s.width N) b (integerRescale N s.seed) hb.1
    (integerRescale_periodic N s.periodic)

theorem measurable_coefficient (N : ℕ) : Measurable (s.coefficient hb N) :=
  piecewiseCompositeOnTorus_measurable _ _ _ _ _

theorem coefficient_bounds (N : ℕ) (q : Cell.Torus n) :
    s.coefficient hb N q ∈ Icc s.lower s.upper :=
  piecewiseCompositeOnTorus_mem_Icc (s.width_pos N) (s.width_le N) _ _ _ _
    s.background_bounds (fun x => s.seed_bounds ((N:ℝ) • x)) q

theorem coefficient_abs (N : ℕ) : ∀ᵐ q ∂volume, |s.coefficient hb N q| ≤ s.upper :=
  .of_forall fun q => by
    rw [abs_of_nonneg (s.lower_pos.le.trans (s.coefficient_bounds hb N q).1)]
    exact (s.coefficient_bounds hb N q).2

def material (N : ℕ) : Cell.Electric n →L[ℂ] Cell.Electric n :=
  Cell.scalarMaterial (s.coefficient hb N) (s.measurable_coefficient hb N).aemeasurable
    (s.coefficient_abs hb N)

/-- The exact Bloch frequencies of the same sharp dielectric, over all cells
in the physical momentum box. -/
def frequencies (N : ℕ) : Set ℝ :=
  {ν | ∃ k ∈ Floquet.momentumBox 1, ∃ H E, H ≠ 0 ∧ Cell.Pair k (s.material hb N) (ν^2) H E}

theorem cutoff_count (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ F : Finset ℝ, (↑F : Set ℝ) = Cell.positiveFrequencies 0 (s.material hb N) (B*N) ∧
        (F.card : ℝ) ≤ K * (N : ℝ)^n :=
  Cell.polynomial_frequency_count _ s.lower_pos
    (fun _ => Cell.norm_scalarMaterial_le _ _ _ (s.lower_pos.le.trans
      ((s.background_bounds 0).1.trans (s.background_bounds 0).2)))
    (fun N => Cell.scalarMaterial_coercive _ _ _ (.of_forall fun q => (s.coefficient_bounds hb N q).1))
    (fun _ => Cell.scalarMaterial_symmetric _ _ _)

end StripFamily
end MaxwellND
