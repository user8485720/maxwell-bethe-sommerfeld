import MaxwellND.Dilation
import MaxwellND.ScalarGap
import MaxwellND.FloquetCell
import MaxwellND.Statement
import MaxwellND.DiagonalWeakExclusion

/-! A small-contrast smooth scalar seed and its physical unit-cell material. -/

noncomputable section

namespace MaxwellND.Cell

open MeasureTheory Set Filter
open scoped BoundedContinuousFunction ContDiff Topology

local instance scalarSeedCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance scalarSeedCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n : ℕ}

def scalarContrast (n : ℕ) (η : ℝ) : ℝ :=
  max (1 - (1 + 2 * η) * (1 - Real.sqrt (6 * η)) ^ n)
    ((1 + 2 * η) * (1 + Real.sqrt (6 * η)) ^ n - 1)

/-- Arbitrarily small diagonal contrast gives arbitrarily small scalar contrast. -/
theorem exists_scalarContrast_lt (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ η : ℝ, 0 < η ∧ 6 * η < 1 ∧ scalarContrast n η < α := by
  have hc : Continuous (scalarContrast n) := by
    unfold scalarContrast
    fun_prop
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) α hα
  let η := min (r / 2) (1 / 12)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hsix : 6 * η < 1 := by linarith [min_le_right (r / 2) (1 / 12 : ℝ)]
  have hnear : dist η 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη]
    exact (min_le_left _ _).trans_lt (by linarith)
  have h0 : scalarContrast n 0 = 0 := by simp [scalarContrast]
  have hval := h hnear
  rw [h0, Real.dist_eq, sub_zero] at hval
  exact ⟨η, hη, hsix, (le_abs_self _).trans_lt hval⟩

/-- The concrete Fourier-cell multiplier of a physical smooth scalar profile. -/
def scalarSeedMaterial (s : Space n →ᵇ ℝ)
    (hp : Physical.LatticePeriodic 1 (s : Space n → ℝ)) : Electric n →L[ℂ] Electric n :=
  let a := realOnCell hp s.continuous
  scalarMaterial a a.continuous.aemeasurable (realOnCell_aeBound hp s.continuous)

/-- Small smooth scalar coefficient with a fixed positive interval on which
all physical unit-cell weak pairs vanish. -/
structure ScalarCellSeed (n : ℕ) (α : ℝ) where
  coefficient : Space n →ᵇ ℝ
  periodic : Physical.LatticePeriodic 1 (coefficient : Space n → ℝ)
  positive : ∀ x, 0 < coefficient x
  smooth : ContDiff ℝ ∞ (coefficient : Space n → ℝ)
  contrast : dist coefficient (BoundedContinuousFunction.const (Space n) 1) < α
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  lower_lt_upper : lower < upper
  no_pair : ∀ k ∈ Floquet.momentumBox 1, ∀ z ∈ Icc lower upper, ∀ B E,
    Pair k (scalarSeedMaterial coefficient periodic) z B E → B = 0 ∧ E = 0

theorem ScalarCellSeed.isDielectric {α : ℝ} (S : ScalarCellSeed n α) :
    IsDielectric S.coefficient α := by
  refine ⟨?_, S.positive, S.contrast⟩
  intro m x
  have hshift : latticeTranslate m x = x + Physical.lattice 1 m := by
    funext i
    simp [latticeTranslate, Physical.lattice]
  rw [hshift]
  exact S.periodic m x

/-- The same exclusion with frequency endpoints, as used by integer compression. -/
theorem ScalarCellSeed.frequency_exclusion {α : ℝ} (S : ScalarCellSeed n α) :
    0 < Real.sqrt S.lower ∧ Real.sqrt S.lower < Real.sqrt S.upper ∧
      ∀ k ∈ Floquet.momentumBox 1,
      ∀ z ∈ Icc ((Real.sqrt S.lower)^2) ((Real.sqrt S.upper)^2), ∀ B E,
        Pair k (scalarSeedMaterial S.coefficient S.periodic) z B E → B = 0 ∧ E = 0 := by
  have hu : 0 ≤ S.upper := (S.lower_pos.trans S.lower_lt_upper).le
  refine ⟨Real.sqrt_pos.2 S.lower_pos,
    Real.sqrt_lt_sqrt S.lower_pos.le S.lower_lt_upper, ?_⟩
  simpa only [Real.sq_sqrt S.lower_pos.le, Real.sq_sqrt hu] using S.no_pair

/-- The explicit scalarization preserves the full weak diagonal exclusion.
One finite integer microfrequency works throughout the closed energy window. -/
theorem exists_scalarCellSeed_of_diagonal {α η a b : ℝ}
    (hη : 0 < η) (hsix : 6 * η < 1) (hα : scalarContrast n η < α)
    (lam : Physical.Diagonal n) (hs : ∀ i, ContDiff ℝ ∞ (lam i))
    (hp : ∀ i, Physical.LatticePeriodic 1 (lam i))
    (hc : ∀ i x, |lam i x - 1| ≤ η)
    (ha : 0 < a) (hab : a < b)
    (hex : ∀ k ∈ Floquet.momentumBox 1, ∀ z ∈ Icc a b, ∀ B E,
      Pair k (slowMaterial lam (fun i => (hs i).continuous) hp) z B E → B = 0 ∧ E = 0) :
    Nonempty (ScalarCellSeed n α) := by
  let c := 1 + 2 * η
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hr (i : Fin n) (x : Space n) : 0 < lam i x ∧ lam i x < c := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hc i x)
    dsimp [c]
    constructor <;> linarith
  have heg := eventually_noPair_oscillatoryMaterial_of_slowMaterial hc0 lam hs hr hp
    (Floquet.isCompact_momentumBox (dim := n) 1) ha hab.le hex
  obtain ⟨N, hN⟩ := eventually_atTop.mp heg
  let s0 := Physical.scalar c lam (N+1)
  have hper : Physical.LatticePeriodic 1 s0 := by
    have hper' : ∀ i, Physical.LatticePeriodic ((1:ℕ):ℝ) (lam i) := by
      simpa only [Nat.cast_one] using hp
    simpa only [Nat.cast_one] using Physical.scalar_periodic c lam (P := 1) hper' (N+1)
  have hsm : ContDiff ℝ ∞ s0 := Physical.scalar_smooth hc0 lam hs hr (N+1)
  have hbound (x : Space n) : 0 < s0 x ∧ |s0 x - 1| ≤ scalarContrast n η :=
    Physical.scalar_weak_contrast hη hsix lam hc (N+1) x
  have hbounded (x : Space n) : ‖s0 x‖ ≤ 1 + scalarContrast n η := by
    rw [Real.norm_eq_abs, abs_of_pos (hbound x).1]
    linarith [(abs_le.mp (hbound x).2).2]
  let s : Space n →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨s0, hsm.continuous⟩
    (2 * (1 + scalarContrast n η))
    (BoundedContinuousFunction.dist_le_two_norm' hbounded)
  have hs_dist : dist s (BoundedContinuousFunction.const (Space n) 1) < α := by
    have hnonneg : 0 ≤ scalarContrast n η := (abs_nonneg _).trans (hbound 0).2
    refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le hnonneg).2 ?_) hα
    intro x
    rw [Real.dist_eq]
    exact (hbound x).2
  refine ⟨⟨s,hper,fun x => (hbound x).1,hsm,hs_dist,a,b,ha,hab,?_⟩⟩
  exact hN N le_rfl


/-- The actual principal-axis diagonal weights furnished by the unit-cell
grating theorem. -/
def axisDiagonal (D : ℕ) (W : ℝ →ᵇ ℝ) : Physical.Diagonal (D + 1) :=
  fun i x => 1 + ∑ j, (principalAxes i - principalAxes j) * W (x j)

theorem axisDiagonal_smooth (D : ℕ) {W : ℝ →ᵇ ℝ}
    (hs : ContDiff ℝ ∞ (W : ℝ → ℝ)) (i : Fin (D + 1)) :
    ContDiff ℝ ∞ (axisDiagonal D W i) := by
  unfold axisDiagonal
  apply contDiff_const.add
  exact ContDiff.sum fun j _ => contDiff_const.mul (hs.comp (contDiff_apply ℝ ℝ j))

theorem axisDiagonal_periodic (D : ℕ) {W : ℝ →ᵇ ℝ} (hp : Function.Periodic W 1)
    (i : Fin (D + 1)) : Physical.LatticePeriodic 1 (axisDiagonal D W i) := by
  intro m x
  have h (j : Fin (D+1)) : W ((x + Physical.lattice 1 m) j) = W (x j) := by
    simpa only [Physical.lattice, Pi.add_apply, one_mul, mul_one, zsmul_one] using (hp.int_mul (m j)) (x j)
  simp only [axisDiagonal, h]

theorem axisDiagonal_contrast (D : ℕ) {W : ℝ →ᵇ ℝ} {δ : ℝ}
    (hW : ∀ t, |W t| ≤ δ) (i : Fin (D+1)) (x : Space (D+1)) :
    |axisDiagonal D W i x - 1| ≤ ((D+1 : ℕ) : ℝ) * (D : ℝ) * δ := by
  rw [axisDiagonal, add_sub_cancel_left]
  calc
    _ ≤ ∑ j : Fin (D+1), |(principalAxes i - principalAxes j) * W (x j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (D+1), (D : ℝ) * δ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (axisValue_distance (axisValue_bounds i) j)
        (hW (x j)) (abs_nonneg _) (Nat.cast_nonneg D)
    _ = ((D+1 : ℕ) : ℝ) * (D : ℝ) * δ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]


/-- The weak-regularity input is smooth representability of the electric
component of every positive-energy weak pair for a smooth unit-period
positive diagonal permittivity. It does not assume spectral exclusion. -/
def DiagonalPairRegularity (n : ℕ) : Prop :=
  ∀ (lam : Physical.Diagonal n) (hs : ∀ j, ContDiff ℝ ∞ (lam j))
    (hp : ∀ j, Physical.LatticePeriodic 1 (lam j))
    (_hpositive : ∀ j x, 0 < lam j x) (k : Symbol.Wavevector n) (z : ℝ),
    0 < z → ∀ B E,
      Pair k (slowMaterial lam (fun j => (hs j).continuous) hp) z B E →
      HasSmoothPeriodicRepresentative E

/-- From the principal-axis grating and weak diagonal regularity, choose one
actual finite-frequency scalar seed of arbitrarily small contrast. -/
theorem exists_scalarCellSeed (D : ℕ) (hD : 2 ≤ D) {α : ℝ} (hα : 0 < α)
    (regularity : DiagonalPairRegularity (D+1)) : Nonempty (ScalarCellSeed (D+1) α) := by
  obtain ⟨η, hη, hsix, hcontrast⟩ := exists_scalarContrast_lt (D+1) hα
  let M : ℝ := ((D+1 : ℕ) : ℝ) * (D : ℝ)
  have hD' : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := η / M
  obtain ⟨W, a, b, hpW, hsW, hW, ha, hab, hgap⟩ :=
    Smooth.exists_smooth_unit_diagonal_cell_exclusion D hD (div_pos hη hM : 0 < δ)
  let lam := axisDiagonal D W
  have hs : ∀ j, ContDiff ℝ ∞ (lam j) := axisDiagonal_smooth D hsW
  have hp : ∀ j, Physical.LatticePeriodic 1 (lam j) := axisDiagonal_periodic D hpW
  have hc (i : Fin (D+1)) (x : Space (D+1)) : |lam i x - 1| ≤ η := by
    have hb : |lam i x - 1| ≤ M * δ := axisDiagonal_contrast D hW i x
    have hcancel : M * δ = η := by dsimp [δ]; field_simp
    exact hb.trans_eq hcancel
  have hpositive (i : Fin (D+1)) (x : Space (D+1)) : 0 < lam i x := by
    linarith [(abs_le.mp (hc i x)).1]
  apply exists_scalarCellSeed_of_diagonal hη hsix hcontrast lam hs hp hc ha hab
  intro k _ z hz B E hPair
  have hzpos : 0 < z := ha.trans_le hz.1
  exact eq_zero_of_diagonalPair_of_smoothRepresentative k lam (fun i => (hs i).continuous)
    hp hzpos (hgap z hz) hPair (regularity lam hs hp hpositive k z hzpos B E hPair)

end MaxwellND.Cell
