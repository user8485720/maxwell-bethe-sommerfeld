import MaxwellND.RegularityDifference
import MaxwellND.CellProfiles

/-! # First electric regularity for physical diagonal materials -/

noncomputable section
namespace MaxwellND.Cell

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000

local instance regMaterialMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance regMaterialHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance regMaterialProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n : ℕ}

/-- A pointwise positive diagonal multiplication operator is coercive on the
actual Fourier-cell Hilbert space. -/
theorem diagonal_quadratic_of_representation
    (A : Electric n →L[ℂ] Electric n) (a : Fin n → Torus n → ℝ)
    (hrep : ∀ u : Electric n, ∀ᵐ x ∂volume, ∀ j,
      cellFourier n (Fin n) (A u) x j = (a j x : ℂ) * cellFourier n (Fin n) u x j)
    {m : ℝ} (hm : ∀ᵐ x ∂volume, ∀ j, m ≤ a j x) (u : Electric n) :
    m*‖u‖^2 ≤ (inner ℂ u (A u)).re := by
  let F := cellFourier n (Fin n)
  rw [← F.norm_map u, ← F.inner_map_map u (A u),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, L2.inner_def]
  change m * RCLike.re (∫ x, inner ℂ (F u x) (F u x)) ≤
    RCLike.re (∫ x, inner ℂ (F u x) (F (A u) x))
  have h₀ := L2.integrable_inner (𝕜 := ℂ) (F u) (F u)
  have h₁ := L2.integrable_inner (𝕜 := ℂ) (F u) (F (A u))
  rw [← integral_re h₀, ← integral_re h₁, ← integral_const_mul]
  apply integral_mono_ae (h₀.re.const_mul _) h₁.re
  filter_upwards [hrep u, hm] with x hu hx
  change m * (inner ℂ (F u x) (F u x)).re ≤ (inner ℂ (F u x) (F (A u) x)).re
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [show F (A u) x j = (a j x : ℂ) * F u x j from hu j]
  change m*(inner ℂ (F u x j) (F u x j)).re ≤
    (inner ℂ (F u x j) ((a j x : ℂ) • F u x j)).re
  rw [inner_smul_right, Complex.re_ofReal_mul]
  have hnorm : (inner ℂ (F u x j) (F u x j)).re = ‖F u x j‖^2 := by
    change RCLike.re (inner ℂ (F u x j) (F u x j)) = ‖F u x j‖^2
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (F u x j)
  rw [hnorm]
  exact mul_le_mul_of_nonneg_right (hx j) (sq_nonneg _)

/-- An exact diagonal representation turns the translation commutator into
the pointwise coefficient increment on the translated input. -/
theorem diagonal_difference_bound_of_representation
    (A : Electric n →L[ℂ] Electric n) (a : Fin n → Torus n → ℝ)
    (hrep : ∀ u : Electric n, ∀ᵐ x ∂volume, ∀ j,
      cellFourier n (Fin n) (A u) x j = (a j x : ℂ) * cellFourier n (Fin n) u x j)
    {K : ℝ} (hK : 0 ≤ K) (j : Fin n) (t : ℝ) (ht : t ≠ 0)
    (hLip : ∀ i q, |a i (q+cellOffset j t)-a i q| ≤ K*|t|) (u : Electric n) :
    ‖cellDifference j t (A u) - A (cellDifference j t u)‖ ≤ K*‖u‖ := by
  let s := cellOffset j t
  let V := cellTranslate s u
  let F := cellFourier n (Fin n)
  have hlin : cellDifference j t (A u) - A (cellDifference j t u) =
      (t : ℂ)⁻¹ • (cellTranslate s (A u) - A V) := by
    simp only [cellDifference, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, map_smul, map_sub, V, s, smul_sub]
    abel
  rw [hlin, ← F.norm_map _, ← norm_cellTranslate s u, ← F.norm_map (cellTranslate s u),
    map_smul, map_sub]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  let X := F (cellTranslate s (A u))
  let Y := F (A V)
  have hshift : ∀ᵐ q ∂volume, ∀ i, F (A u) (q+s) i = (a i (q+s) : ℂ) * F u (q+s) i :=
    (measurePreserving_add_right (volume : Measure (Torus n)) s).quasiMeasurePreserving.tendsto_ae.eventually
      (hrep u)
  change ∀ᵐ q ∂volume, ‖((t : ℂ)⁻¹ • (X-Y)) q‖ ≤ K * ‖F V q‖
  filter_upwards [Lp.coeFn_smul ((t : ℂ)⁻¹) (X-Y), Lp.coeFn_sub X Y,
    cellTranslate_ae s (A u), cellTranslate_ae s u, hshift, hrep V] with q hsm hsub hx hv htr hy
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply, PiLp.smul_apply, PiLp.sub_apply]
  change ‖(t : ℂ)⁻¹ * (F (cellTranslate s (A u)) q i - F (A V) q i)‖^2 ≤ _
  rw [hx, htr i, show F (A V) q i = _ from hy i]
  have hv' : F V q = F u (q+s) := hv
  rw [← hv', ← sub_mul, ← mul_assoc, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [norm_mul, norm_mul, norm_inv, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ |t|⁻¹ * (K*|t|) := mul_le_mul_of_nonneg_left (hLip i q) (inv_nonneg.mpr (abs_nonneg _))
    _ = K := by rw [mul_comm K _, ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr ht).ne', one_mul]

theorem slowMaterial_rep (lam : Physical.Diagonal n)
    (hs : ∀ i, Continuous (lam i)) (hp : ∀ i, Physical.LatticePeriodic 1 (lam i))
    (u : Electric n) :
    ∀ᵐ x ∂volume, ∀ j, cellFourier n (Fin n) (slowMaterial lam hs hp u) x j =
      (realOnCell (hp j) (hs j) x : ℂ) * cellFourier n (Fin n) u x j := by
  unfold slowMaterial
  exact diagonalMaterial_ae _ _ _ u

theorem directional_lipschitz_periodic (lam : Physical.Diagonal n)
    (hp : ∀ i, Physical.LatticePeriodic 1 (lam i)) (hs : ∀ i, ContDiff ℝ 1 (lam i)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (i j : Fin n) (x : Physical.X n) (t : ℝ),
      |lam i (x+t • Floquet.axisVector j) - lam i x| ≤ K*|t| := by
  let d (i j : Fin n) (x : Physical.X n) : ℝ :=
    fderiv ℝ (lam i) x (Floquet.axisVector j)
  have hdper (i j : Fin n) : Physical.LatticePeriodic 1 (d i j) := by
    intro m x
    change d i j (x+Floquet.latticeVector 1 m) = d i j x
    have heq : (fun y => lam i (y+Floquet.latticeVector 1 m)) = lam i :=
      funext (hp i m)
    simp only [d, ← fderiv_comp_add_right (Floquet.latticeVector 1 m), heq]
  have hdc (i j : Fin n) : Continuous (d i j) :=
    ((hs i).continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk continuous_const)
  let D (i j : Fin n) := realOnCell (hdper i j) (hdc i j)
  let g (q : Torus n) : ℝ := ∑ i : Fin n, ∑ j : Fin n, ‖D i j q‖
  have hgc : Continuous g :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (D i j).continuous.norm
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hgc.continuousOn
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Set.mem_univ _))
  have hb (i j : Fin n) (x : Physical.X n) : ‖d i j x‖ ≤ K := by
    let q := Smooth.cellProjection 1 x
    have hfirst : ‖D i j q‖ ≤ ∑ l : Fin n, ‖D i l q‖ :=
      Finset.single_le_sum (s := Finset.univ) (f := fun l => ‖D i l q‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have hsecond : (∑ l : Fin n, ‖D i l q‖) ≤ g q :=
      Finset.single_le_sum (s := Finset.univ) (f := fun p => ∑ l : Fin n, ‖D p l q‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)
    have hbound := hfirst.trans (hsecond.trans ((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using hK q (Set.mem_univ _))))
    simpa only [D,q,realOnCell_projection] using hbound
  refine ⟨K,hK₀,fun i j x t => ?_⟩
  let e := Floquet.axisVector j
  let f (r : ℝ) := lam i (x+r • e)
  have hder (r : ℝ) : HasDerivAt f (d i j (x+r • e)) r := by
    have hpath : HasDerivAt (fun r : ℝ => x+r • e) e r := by
      simpa only [id_eq, one_smul] using (((hasDerivAt_id r).smul_const e).const_add x)
    exact (((hs i).differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt r hpath
  have hd (r : ℝ) : ‖deriv f r‖ ≤ K := by
    rw [(hder r).deriv]
    exact hb i j _
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Set.univ)
    (fun r _ => (hder r).differentiableAt) (fun r _ => hd r)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  simpa only [f,e,zero_smul,add_zero,sub_zero,Real.norm_eq_abs] using h

theorem cellProjection_offset (x : Physical.X n) (j : Fin n) (t : ℝ) :
    Smooth.cellProjection 1 (x+t • Floquet.axisVector j) =
      Smooth.cellProjection 1 x + cellOffset j t := by
  funext i
  simp only [Smooth.cellProjection, cellOffset, Floquet.axisVector,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_one, AddCircle.coe_add]

/-- Both weak fields of an actual nonzero-energy Fourier pair have first
Sobolev derivatives for a uniformly positive, differentiable diagonal profile. -/
theorem cellH1_of_smooth_diagonal_pair (lam : Physical.Diagonal n)
    (hp : ∀ i, Physical.LatticePeriodic 1 (lam i)) (hs : ∀ i, ContDiff ℝ 1 (lam i))
    {m z : ℝ} (hm : 0 < m) (hmin : ∀ i x, m ≤ lam i x) (hz : z ≠ 0)
    {k : Symbol.Wavevector n} {B : Magnetic n} {E : Electric n}
    (h : Pair k (slowMaterial lam (fun i => (hs i).continuous) hp) z B E) :
    CellH1 B ∧ CellH1 E := by
  let A := slowMaterial lam (fun i => (hs i).continuous) hp
  let a (i : Fin n) (q : Torus n) := realOnCell (hp i) (hs i).continuous q
  have hrep := slowMaterial_rep lam (fun i => (hs i).continuous) hp
  obtain ⟨K,hK,hLip⟩ := directional_lipschitz_periodic lam hp hs
  apply cellH1_of_pair_with_commutators A hm hK hz
    (diagonal_quadratic_of_representation A a hrep ?_) ?_ h
  · apply ae_of_all
    intro q i
    obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective one_ne_zero q
    simpa only [a,realOnCell_projection] using hmin i x
  · intro j t ht u
    apply diagonal_difference_bound_of_representation A a hrep hK j t ht _ u
    intro i q
    obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective one_ne_zero q
    rw [← cellProjection_offset]
    simpa only [a,realOnCell_projection] using hLip i j x t

end MaxwellND.Cell
