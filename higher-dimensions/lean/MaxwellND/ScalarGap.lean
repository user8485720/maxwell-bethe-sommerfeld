import MaxwellND.PlaneCell
import MaxwellND.GapTransfer

/-! Transfer of positive compact cell gaps from the actual diagonal multiplier
to the explicit smooth scalar approximants. -/

noncomputable section

namespace MaxwellND.Cell

open MeasureTheory Set Filter
open scoped BigOperators ContDiff InnerProductSpace Topology

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n : ℕ}

private theorem amplitude_bound_on_profile {c : ℝ} (hc : 0 < c) {f : Physical.X n → ℝ}
    (hs : Continuous f) (hp : Physical.LatticePeriodic 1 f) (hr : ∀ x, 0 < f x ∧ f x < c) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ x, Maxwell.ScalarTransfer.amplitude c (f x) ≤ b := by
  let F (x : Physical.X n) := Maxwell.ScalarTransfer.amplitude c (f x)
  have hFc : Continuous F := by
    unfold F Maxwell.ScalarTransfer.amplitude
    fun_prop
  have hFp : Physical.LatticePeriodic 1 F :=
    fun m x => congrArg (Maxwell.ScalarTransfer.amplitude c) (hp m x)
  let A := realOnCell hFp hFc
  obtain ⟨q, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (univ : Set (Torus n)).Nonempty) A.continuous.continuousOn
  obtain ⟨y, hy⟩ := Smooth.cellProjection_surjective (d := n) (show (1:ℝ) ≠ 0 by norm_num) q
  have hq : A q = F y := by
    rw [← hy]
    exact realOnCell_projection hFp hFc y
  obtain ⟨h₀, h₁, _⟩ := Maxwell.ScalarTransfer.amplitude_circle hc (hr y).1 (hr y).2.le
  refine ⟨A q, by rw [hq]; exact h₀, by rw [hq]; exact h₁, ?_⟩
  intro x
  change F x ≤ A q
  rw [← realOnCell_projection hFp hFc x]
  exact hmax (Set.mem_univ _)

/-- The physical scalar profiles have a common positive dielectric bound and
a common finite upper bound at every integer microfrequency. -/
theorem scalar_uniform_elliptic {c : ℝ} (hc : 0 < c) (lam : Physical.Diagonal n)
    (hs : ∀ j, Continuous (lam j)) (hr : ∀ j x, 0 < lam j x ∧ lam j x < c)
    (hp : ∀ j, Physical.LatticePeriodic 1 (lam j)) :
    ∃ m M : ℝ, 0 < m ∧ 0 ≤ M ∧
      ∀ N x, m ≤ Physical.scalar c lam N x ∧ Physical.scalar c lam N x ≤ M := by
  choose b hb₀ hb₁ hb using fun i => amplitude_bound_on_profile hc (hs i) (hp i) (hr i)
  let m := c * ∏ j, (1 - b j)
  let M := c * 2^n
  have hm : 0 < m := mul_pos hc (Finset.prod_pos (fun j _ => sub_pos.mpr (hb₁ j)))
  refine ⟨m, M, hm, by dsimp [M]; positivity, fun N x => ?_⟩
  let y : Physical.X n := (N:ℝ) • x
  let F (j : Fin n) := Maxwell.ScalarTransfer.factor (Maxwell.ScalarTransfer.amplitude c (lam j x)) (y j)
  have hF (j : Fin n) : 1 - b j ≤ F j ∧ F j ≤ 2 := by
    have ha : 0 ≤ Maxwell.ScalarTransfer.amplitude c (lam j x) := Real.sqrt_nonneg _
    have hlo := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (2*Real.pi*y j)) ha
    have hhi := mul_le_mul_of_nonneg_left (Real.cos_le_one (2*Real.pi*y j)) ha
    unfold F Maxwell.ScalarTransfer.factor
    constructor <;> linarith [hb₁ j, hb j x]
  change m ≤ c * (∏ j, F j) ∧ c * (∏ j, F j) ≤ M
  constructor
  · exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun j _ => sub_nonneg.mpr (hb₁ j).le) (fun j _ => (hF j).1)) hc.le
  · have hprod : (∏ j, F j) ≤ ∏ _j : Fin n, (2:ℝ) := Finset.prod_le_prod
      (fun j _ => (sub_nonneg.mpr (hb₁ j).le).trans (hF j).1) (fun j _ => (hF j).2)
    simpa [M] using mul_le_mul_of_nonneg_left hprod hc.le

/-- The actual diagonal physical multiplier is self-adjoint for real profiles. -/
theorem slowMaterial_isSelfAdjoint (lam : Physical.Diagonal n)
    (hs : ∀ j, Continuous (lam j)) (hp : ∀ j, Physical.LatticePeriodic 1 (lam j)) :
    IsSelfAdjoint (slowMaterial lam hs hp) := by
  let a (j : Fin n) := realOnCell (hp j) (hs j)
  have hM (j : Fin n) : ∀ᵐ x ∂volume, |a j x| ≤ ∑ i, ‖a i‖ :=
    (realOnCell_aeBound (hp j) (hs j)).mono fun _ h => h.trans
      (Finset.single_le_sum (f := fun i => ‖a i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j))
  change IsSelfAdjoint (diagonalMaterial (fun j => a j) (fun j => (a j).continuous.aemeasurable) hM)
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  let A := diagonalMaterial (fun j => a j) (fun j => (a j).continuous.aemeasurable) hM
  let F := cellFourier n (Fin n)
  change inner ℂ (A u) v = inner ℂ u (A v)
  rw [← F.inner_map_map (A u) v, ← F.inner_map_map u (A v), L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [diagonalMaterial_ae (fun j => a j) (fun j => (a j).continuous.aemeasurable) hM u,
    diagonalMaterial_ae (fun j => a j) (fun j => (a j).continuous.aemeasurable) hM v] with x hu hv
  change inner ℂ (F (A u) x) (F v x) = inner ℂ (F u x) (F (A v) x)
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hu' : F (A u) x i = (a i x : ℂ) * F u x i := hu i
  have hv' : F (A v) x i = (a i x : ℂ) * F v x i := hv i
  rw [hu', hv', map_mul, Complex.conj_ofReal]
  ring

/-- The scalar Fourier multipliers share the dielectric bounds of their
explicit spatial coefficients. -/
theorem oscillatoryMaterial_controls {c : ℝ} (hc : 0 < c) (lam : Physical.Diagonal n)
    (hs : ∀ j, ContDiff ℝ ∞ (lam j)) (hr : ∀ j x, 0 < lam j x ∧ lam j x < c)
    (hp : ∀ j, Physical.LatticePeriodic 1 (lam j)) :
    ∃ m M : ℝ, 0 < m ∧
      (∀ N, ‖oscillatoryMaterial hc lam hs hr hp N‖ ≤ M) ∧
      (∀ N u, m * ‖u‖^2 ≤ (inner ℂ (oscillatoryMaterial hc lam hs hr hp N u) u).re) ∧
      ∀ N, IsSelfAdjoint (oscillatoryMaterial hc lam hs hr hp N) := by
  obtain ⟨m, M, hm, hM, hb⟩ := scalar_uniform_elliptic hc lam
    (fun j => (hs j).continuous) hr hp
  have hcast : ∀ i, Physical.LatticePeriodic ((1:ℕ):ℝ) (lam i) := by
    simpa only [Nat.cast_one] using hp
  have hper (N : ℕ) : Physical.LatticePeriodic 1 (Physical.scalar c lam (N+1)) := by
    simpa only [Nat.cast_one] using Physical.scalar_periodic c lam (P := 1) hcast (N+1)
  have hcon (N : ℕ) : Continuous (Physical.scalar c lam (N+1)) :=
    (Physical.scalar_smooth hc lam hs hr (N+1)).continuous
  let a (N : ℕ) := realOnCell (hper N) (hcon N)
  have hpoint (N : ℕ) (q : Torus n) : m ≤ a N q ∧ a N q ≤ M := by
    obtain ⟨x, rfl⟩ := Smooth.cellProjection_surjective (d := n) (show (1:ℝ) ≠ 0 by norm_num) q
    simpa [a, realOnCell_projection] using hb (N+1) x
  have habs (N : ℕ) : ∀ᵐ q ∂volume, |a N q| ≤ M := ae_of_all _ (fun q =>
    (abs_of_nonneg (hm.le.trans (hpoint N q).1)).trans_le (hpoint N q).2)
  have heq (N : ℕ) : oscillatoryMaterial hc lam hs hr hp N =
      scalarMaterial (a N) (a N).continuous.aemeasurable (habs N) := by
    apply ContinuousLinearMap.ext
    intro u
    let F := cellFourier n (Fin n)
    apply F.injective
    apply Lp.ext
    filter_upwards [scalarMaterial_ae (a N) (a N).continuous.aemeasurable
      (realOnCell_aeBound (hper N) (hcon N)) u,
      scalarMaterial_ae (a N) (a N).continuous.aemeasurable (habs N) u] with q h₁ h₂
    exact h₁.trans h₂.symm
  refine ⟨m, M, hm, ?_, ?_, ?_⟩
  · intro N
    rw [heq N]
    exact norm_scalarMaterial_le (a N) (a N).continuous.aemeasurable (habs N) hM
  · intro N u
    rw [heq N]
    change m * ‖u‖^2 ≤ RCLike.re (inner ℂ (scalarMaterial (a N)
      (a N).continuous.aemeasurable (habs N) u) u)
    rw [inner_re_symm (𝕜 := ℂ)]
    exact scalarMaterial_coercive (a N) (a N).continuous.aemeasurable (habs N)
      (ae_of_all _ (fun q => (hpoint N q).1)) u
  · intro N
    rw [heq N]
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (scalarMaterial_symmetric (a N) (a N).continuous.aemeasurable (habs N))

/-- Every compact positive cell window excluded by the actual smooth
diagonal dielectric is eventually excluded by the explicit smooth scalar dielectric,
uniformly in the compact set of Bloch wavevectors. -/
theorem eventually_noPair_oscillatoryMaterial_of_slowMaterial {c : ℝ} (hc : 0 < c)
    (lam : Physical.Diagonal n)
    (hs : ∀ j, ContDiff ℝ ∞ (lam j)) (hr : ∀ j x, 0 < lam j x ∧ lam j x < c)
    (hp : ∀ j, Physical.LatticePeriodic 1 (lam j))
    {K : Set (Symbol.Wavevector n)} (hK : IsCompact K)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hex : ∀ k ∈ K, ∀ z ∈ Icc a b, ∀ B E,
      Pair k (slowMaterial lam (fun j => (hs j).continuous) hp) z B E → B = 0 ∧ E = 0) :
    ∀ᶠ N : ℕ in atTop,
      ∀ k ∈ K, ∀ z ∈ Icc a b, ∀ B E,
        Pair k (oscillatoryMaterial hc lam hs hr hp N) z B E → B = 0 ∧ E = 0 := by
  obtain ⟨m,M,hm,hM,hco,hsa⟩ := oscillatoryMaterial_controls hc lam hs hr hp
  refine eventually_noPair_of_moving_cellCorrectors _ _ hm hM hco hsa
    (slowMaterial_isSelfAdjoint lam (fun j => (hs j).continuous) hp)
    hK ha hab ?_ hex
  intro ι hι k hk
  obtain ⟨L,hL⟩ := hK.isBounded.subset_closedBall (0 : Symbol.Wavevector n)
  refine moving_correctors_of_oscillatoryMaterial hc lam hs hr hp k
    (κ := max L 0) (le_max_right _ _) ?_ hι
  intro j i
  have hn := hL (hk j)
  rw [Metric.mem_closedBall, dist_zero_right] at hn
  exact ((show |k j i| ≤ ‖k j‖ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (k j) i).trans hn).trans
    (le_max_left _ _)

end MaxwellND.Cell

#print axioms MaxwellND.Cell.eventually_noPair_oscillatoryMaterial_of_slowMaterial
