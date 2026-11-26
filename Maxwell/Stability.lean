import Maxwell.Resolvent
import Maxwell.Limit
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Material stability of magnetic min–max energies

The common form domain enters through normalized trial vectors, whose curl
energy densities are independent of the dielectric. This module calculates
how the pointwise material ratio propagates through the integral, the supremum
on a trial subspace, and the infimum over subspaces. Identification of those
levels with the full Maxwell spectrum is an explicit Floquet/min–max input.
-/

noncomputable section
namespace Maxwell

open Set MeasureTheory
open scoped ENNReal BoundedContinuousFunction

/-! The nonnegative integral avoids any silent value assigned to a divergent
Bochner integral. Finite spectral energies are represented by `ENNReal.ofReal`. -/

/-- Squared Euclidean norm of the three components of an L² curl. -/
def curlDensity (c : Field) (x : Space) : ℝ≥0∞ :=
  ∑ j : Fin 3, ENNReal.ofReal (‖c j x‖ ^ 2)

/-- Magnetic energy on the supplied integration cell (or on the whole space
when `μ = volume`). For `c = curl u`, the integrand is `|curl u|²/a`. -/
def magneticEnergy {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a : X → ℝ) (ρ : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (a x)⁻¹ * ρ x ∂μ


/-- An L² field supplies a finite unweighted curl density. Applied to the
weak curl representative in `MagneticGraph`, this is the common form-domain
integrability statement on the whole space. -/
theorem curlDensity_integral_finite (c : Field) :
    (∫⁻ x, curlDensity c x ∂volume) < ⊤ := by
  have h (j : Fin 3) : Integrable (fun x : Space ↦ ‖c j x‖^2) volume :=
    (Lp.memLp (c j)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  unfold curlDensity
  rw [lintegral_finset_sum' Finset.univ (fun j _ ↦ (h j).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
  apply ENNReal.sum_lt_top.mpr
  intro j _
  apply lt_top_iff_ne_top.mpr
  exact (lintegral_ofReal_ne_top_iff_integrable (h j).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr (h j)

/-- A uniformly positive material assigns finite magnetic energy to every
square-integrable curl, with the explicit upper bound from ellipticity. -/
theorem wholeSpace_curl_energy_finite (a : Space → ℝ) {m : ℝ} (hm : 0 < m)
    (ha : ∀ x, m ≤ a x) (c : Field) :
    magneticEnergy volume a (curlDensity c) ≤
      ENNReal.ofReal m⁻¹ * ∫⁻ x, curlDensity c x ∂volume ∧
      magneticEnergy volume a (curlDensity c) < ⊤ := by
  have bound : magneticEnergy volume a (curlDensity c) ≤
      ENNReal.ofReal m⁻¹ * ∫⁻ x, curlDensity c x ∂volume := by
    unfold magneticEnergy
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x ↦ mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (inv_anti₀ hm (ha x))) _
  exact ⟨bound, bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (curlDensity_integral_finite c))⟩

/-- Sup-norm control by `d` and a positive lower bound `m` give the exact
finite relative factors `1 ± d/m` in the reciprocal-coefficient comparison. -/
theorem reciprocal_relative_bounds {a b m d : ℝ} (hm : 0 < m) (ha : m ≤ a)
    (hb : 0 < b) (hd : 0 ≤ d) (close : |a - b| ≤ d) :
    (1 - d/m) * b⁻¹ ≤ a⁻¹ ∧ a⁻¹ ≤ (1 + d/m) * b⁻¹ := by
  have ha' := hm.trans_le ha
  have hd' : d ≤ (d/m)*a := by
    calc
      d = (d/m)*m := (div_mul_cancel₀ d hm.ne').symm
      _ ≤ (d/m)*a := mul_le_mul_of_nonneg_left ha (div_nonneg hd hm.le)
  obtain ⟨h₁, h₂⟩ := abs_le.mp close
  constructor
  · rw [← div_eq_mul_inv, div_le_iff₀ hb, inv_mul_eq_div, le_div_iff₀ ha']
    linarith
  · rw [← div_eq_mul_inv, le_div_iff₀ hb, inv_mul_eq_div, div_le_iff₀ ha']
    linarith

universe u v w

/-- The outer index represents a Bloch vector and an eigenvalue number.
`Plane i` indexes the trial subspaces of the appropriate dimension; `Ray i V`
indexes their normalized vectors. On a cubic cell the intended density is the
squared norm of their covariant curl. -/
structure CurlTrialFamily (X : Type*) where
  Index : Type u
  Plane : Index → Type v
  Ray : (i : Index) → Plane i → Type w
  density : (i : Index) → (V : Plane i) → Ray i V → X → ℝ≥0∞

/-- Min–max applied to a coefficient-independent trial family. -/
def CurlTrialFamily.level {X : Type*} [MeasurableSpace X] (T : CurlTrialFamily X)
    (μ : Measure X) (a : X → ℝ) (i : T.Index) : ℝ≥0∞ :=
  ⨅ V : T.Plane i, ⨆ u : T.Ray i V, magneticEnergy μ a (T.density i V u)

/-- Pointwise comparison of two reciprocal coefficients survives the Rayleigh
integrals and both min–max operations. -/
theorem CurlTrialFamily.level_le_scaled {X : Type*} [MeasurableSpace X]
    (T : CurlTrialFamily X) (μ : Measure X) (a b : X → ℝ) (k : ℝ) (hk : 0 < k)
    (h : ∀ x, (a x)⁻¹ ≤ k * (b x)⁻¹) (i : T.Index) :
    T.level μ a i ≤ ENNReal.ofReal k * T.level μ b i := by
  unfold level
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_ne_zero_iff.mpr hk) ENNReal.ofReal_ne_top]
  apply iInf_mono
  intro V
  rw [ENNReal.mul_iSup]
  apply iSup_mono
  intro u
  unfold magneticEnergy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← mul_assoc, ← ENNReal.ofReal_mul hk.le]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (h x)) _

/-- Both sides of the relative min–max comparison, for every index at once. -/
theorem CurlTrialFamily.level_bounds {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (T : CurlTrialFamily X) (μ : Measure X) (a b : X →ᵇ ℝ) {m : ℝ}
    (hm : 0 < m) (ha : ∀ x, m ≤ a x) (hb : ∀ x, 0 < b x)
    (small : dist a b < m) (i : T.Index) :
    ENNReal.ofReal (1 - dist a b/m) * T.level μ b i ≤ T.level μ a i ∧
    T.level μ a i ≤ ENNReal.ofReal (1 + dist a b/m) * T.level μ b i := by
  let r := dist a b/m
  have hr : 0 ≤ r := div_nonneg dist_nonneg hm.le
  have hlow : 0 < 1-r := sub_pos.mpr ((div_lt_one hm).mpr small)
  have ratios (x : X) := reciprocal_relative_bounds hm (ha x) (hb x) dist_nonneg
    (show |a x-b x| ≤ dist a b by
      simpa only [Real.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist
        (f := a) (g := b) x)
  refine ⟨?_, T.level_le_scaled μ a b _ (by change 0 < 1+r; linarith) (fun x ↦ (ratios x).2) i⟩
  have rev := T.level_le_scaled μ b a (1-r)⁻¹ (inv_pos.mpr hlow) (fun x ↦ ?_) i
  · calc
      ENNReal.ofReal (1-r) * T.level μ b i ≤
            ENNReal.ofReal (1-r) * (ENNReal.ofReal (1-r)⁻¹ * T.level μ a i) :=
        mul_le_mul_right rev _
      _ = T.level μ a i := by rw [← mul_assoc, ← ENNReal.ofReal_mul hlow.le,
        mul_inv_cancel₀ hlow.ne', ENNReal.ofReal_one, one_mul]
  · rw [inv_mul_eq_div, le_div_iff₀ hlow, mul_comm]
    exact (ratios x).1


/-- Identification still required from whole-space Floquet theory and the
fiber min–max theorem. The two implications assert both coverage of the
spectrum and soundness of each finite trial level. -/
def CurlTrialFamily.representsSpectrum (T : CurlTrialFamily Space)
    (μ : Measure Space) (a : Space → ℝ) : Prop :=
  ∀ z : ℝ, z ∈ RealSpectrum a ↔ 0 ≤ z ∧ ∃ i, T.level μ a i = ENNReal.ofReal z

/-- Each perturbed spectral energy has a reference spectral energy at the
same Bloch vector and index. The estimate is uniform over those indices and
requires no bound on their number. -/
theorem nearby_energy_of_minmax (T : CurlTrialFamily Space) (μ : Measure Space)
    (a b : Space →ᵇ ℝ) {m z : ℝ} (hm : 0 < m) (ha : ∀ x, m ≤ a x)
    (hb : ∀ x, 0 < b x) (small : dist a b < m)
    (old : T.representsSpectrum μ a) (new : T.representsSpectrum μ b)
    (hz : z ∈ RealSpectrum b) :
    ∃ y ∈ RealSpectrum a, |y-z| ≤ (dist a b/m)*z := by
  obtain ⟨hz₀, i, hi⟩ := (new z).mp hz
  obtain ⟨lower, upper⟩ := T.level_bounds μ a b hm ha hb small i
  rw [hi] at lower upper
  have fin : T.level μ a i ≠ ⊤ :=
    (upper.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
  let y := (T.level μ a i).toReal
  have hy₀ : 0 ≤ y := ENNReal.toReal_nonneg
  have hrepr : T.level μ a i = ENNReal.ofReal y := (ENNReal.ofReal_toReal fin).symm
  have hr : 0 ≤ dist a b/m := div_nonneg dist_nonneg hm.le
  have hlo : 0 ≤ 1 - dist a b/m := (sub_pos.mpr ((div_lt_one hm).mpr small)).le
  have hhi : 0 ≤ 1 + dist a b/m := by linarith
  rw [hrepr, ← ENNReal.ofReal_mul hlo, ENNReal.ofReal_le_ofReal_iff hy₀] at lower
  rw [hrepr, ← ENNReal.ofReal_mul hhi, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hhi hz₀)] at upper
  exact ⟨y, (old y).mpr ⟨hy₀, i, hrepr⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- A whole-space gap of energy separation `η` persists under sup-norm
displacements below `min m (η*m/B)`, where `B` bounds the test energies.
The Floquet/min–max identification is the only spectral premise. -/
theorem stable_gap_of_minmax (T : CurlTrialFamily Space) (μ : Measure Space)
    (a b : Space →ᵇ ℝ) (K : Set ℝ) {m B η : ℝ} (hm : 0 < m)
    (hB : 0 < B) (ha : ∀ x, m ≤ a x) (hb : ∀ x, 0 < b x)
    (hK : ∀ z ∈ K, z ≤ B) (away : Metric.thickening η K ⊆ (RealSpectrum a)ᶜ)
    (small : dist a b < min m (η*m/B))
    (old : T.representsSpectrum μ a) (new : T.representsSpectrum μ b) :
    K ⊆ (RealSpectrum b)ᶜ := by
  intro z hz hbad
  obtain ⟨y, hy, hdist⟩ := nearby_energy_of_minmax T μ a b hm ha hb
    (small.trans_le (min_le_left _ _)) old new hbad
  have hr : 0 ≤ dist a b/m := div_nonneg dist_nonneg hm.le
  have hbnd := (lt_div_iff₀ hB).mp (small.trans_le (min_le_right _ _))
  have hscale : (dist a b/m)*B < η := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hm]
    exact hbnd
  apply (away (Metric.mem_thickening_iff.mpr ⟨z, hz, ?_⟩)) hy
  rw [Real.dist_eq]
  exact (hdist.trans (mul_le_mul_of_nonneg_left (hK z hz) hr)).trans_lt hscale

/-- A finite closed energy interval needs a single positive material tolerance.
Its separation from the reference spectrum follows from openness of the actual
whole-space graph resolvent. -/
theorem compact_interval_radius_of_minmax (T : CurlTrialFamily Space) (μ : Measure Space)
    (a : Space →ᵇ ℝ) {m l r : ℝ} (hm : 0 < m) (ha : ∀ x, m ≤ a x)
    (old : T.representsSpectrum μ a) (gap : Icc l r ⊆ (RealSpectrum a)ᶜ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ b : Space →ᵇ ℝ, (∀ x, 0 < b x) → dist a b < τ →
      T.representsSpectrum μ b → Icc l r ⊆ (RealSpectrum b)ᶜ := by
  obtain ⟨η, hη, away⟩ :=
    isCompact_Icc.exists_thickening_subset_open (isClosed_realSpectrum a).isOpen_compl gap
  let B := max 1 r
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  exact ⟨min m (η*m/B), lt_min hm (div_pos (mul_pos hη hm) hB), fun b hb hdist new ↦
    stable_gap_of_minmax T μ a b _ hm hB ha hb
      (fun _ hz ↦ hz.2.trans (le_max_right _ _)) away hdist old new⟩


/-- Uniform min–max control yields joint closedness in material and real
energy. Periodicity is used through the common Bloch trial family and
the reference material's positive lower bound. -/
theorem isClosed_spectrum_graph_of_minmax {G : Type*} (shift : G → Space → Space)
    (T : CurlTrialFamily Space) (μ : Measure Space)
    (elliptic : ∀ a : PositivePeriodicCoefficient shift, ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ a.val x)
    (rep : ∀ a : PositivePeriodicCoefficient shift, T.representsSpectrum μ a.val) :
    IsClosed {p : PositivePeriodicCoefficient shift × ℝ | p.2 ∈ RealSpectrum p.1.val} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro p hp
  obtain ⟨m, hm, ha⟩ := elliptic p.1
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp (isClosed_realSpectrum p.1.val).isOpen_compl p.2 hp
  have hK : Icc (p.2 - δ/2) (p.2 + δ/2) ⊆ (RealSpectrum p.1.val)ᶜ := by
    intro z hz
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨τ, hτ, stable⟩ := compact_interval_radius_of_minmax T μ p.1.val hm ha (rep p.1) hK
  refine ⟨min τ (δ/2), lt_min hτ (half_pos hδ), ?_⟩
  intro q hq
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
  have hb : dist p.1.val q.1.val < τ := by
    change dist p.1 q.1 < τ
    rw [dist_comm]
    exact hq.1.trans_le (min_le_left _ _)
  apply stable q.1.val q.1.property.2 hb (rep q.1)
  have hh := hq.2.trans_le (min_le_right _ _)
  rw [Real.dist_eq, abs_lt] at hh
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

end Maxwell
