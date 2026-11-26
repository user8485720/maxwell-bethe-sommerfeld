import MaxwellND.RegularityMaterial
import MaxwellND.RegularitySobolev

/-! # Leibniz rule and all Sobolev orders for physical smooth diagonal cells -/

noncomputable section
namespace MaxwellND.Cell

open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000

local instance regSmoothMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance regSmoothHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance regSmoothProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n : ℕ}

private def materialPartial (lam : Physical.Diagonal n) (j : Fin n) : Physical.Diagonal n :=
  fun i x => fderiv ℝ (lam i) x (Floquet.axisVector j)

private theorem materialPartial_periodic {lam : Physical.Diagonal n}
    (hp : ∀ i, Physical.LatticePeriodic 1 (lam i)) (j : Fin n) (i : Fin n) :
    Physical.LatticePeriodic 1 (materialPartial lam j i) := by
  intro m x
  change materialPartial lam j i (x+Floquet.latticeVector 1 m) = materialPartial lam j i x
  have heq : (fun y => lam i (y+Floquet.latticeVector 1 m)) = lam i := funext (hp i m)
  simp only [materialPartial, ← fderiv_comp_add_right (Floquet.latticeVector 1 m), heq]

private theorem materialPartial_smooth {lam : Physical.Diagonal n}
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (j : Fin n) (i : Fin n) :
    ContDiff ℝ ∞ (materialPartial lam j i) :=
  ((hs i).contDiff_fderiv_apply (m := ∞) (by simp)).comp
    (contDiff_id.prodMk contDiff_const)

private def materialSlope (lam : Physical.Diagonal n) (j : Fin n) (t : ℝ) :
    Physical.Diagonal n :=
  fun i x => t⁻¹*(lam i (x+t • Floquet.axisVector j)-lam i x)

private theorem materialSlope_periodic {lam : Physical.Diagonal n}
    (hp : ∀ i, Physical.LatticePeriodic 1 (lam i)) (j : Fin n) (t : ℝ) (i : Fin n) :
    Physical.LatticePeriodic 1 (materialSlope lam j t i) := by
  intro m x
  change materialSlope lam j t i (x+Floquet.latticeVector 1 m) = materialSlope lam j t i x
  have h (y : Physical.X n) : lam i (y+Floquet.latticeVector 1 m) = lam i y := hp i m y
  simp only [materialSlope, add_right_comm x (Floquet.latticeVector 1 m), h]

private theorem materialSlope_continuous {lam : Physical.Diagonal n}
    (hc : ∀ i, Continuous (lam i)) (j : Fin n) (t : ℝ) (i : Fin n) :
    Continuous (materialSlope lam j t i) :=
  continuous_const.mul (((hc i).comp (continuous_id.add continuous_const)).sub (hc i))

private theorem slowMaterial_dist_bound (lam mu : Physical.Diagonal n)
    (hp : ∀ i, Physical.LatticePeriodic 1 (lam i)) (hq : ∀ i, Physical.LatticePeriodic 1 (mu i))
    (hc : ∀ i, Continuous (lam i)) (hd : ∀ i, Continuous (mu i))
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ i x, |lam i x-mu i x| ≤ K) (u : Electric n) :
    ‖slowMaterial lam hc hp u-slowMaterial mu hd hq u‖ ≤ K*‖u‖ := by
  let F := cellFourier n (Fin n)
  let A := slowMaterial lam hc hp
  let B := slowMaterial mu hd hq
  change ‖A u-B u‖ ≤ _
  rw [← F.norm_map (A u-B u), ← F.norm_map u, map_sub]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (F (A u)) (F (B u)),
    slowMaterial_rep lam hc hp u, slowMaterial_rep mu hd hq u] with q hsub ha hb
  change ‖(F (A u)-F (B u)) q‖ ≤ K*‖F u q‖
  rw [hsub, Pi.sub_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖F (A u) q i-F (B u) q i‖^2 ≤ _
  rw [show F (A u) q i = _ from ha i, show F (B u) q i = _ from hb i,
    ← sub_mul, ← mul_pow, norm_mul]
  apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _ 2
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective one_ne_zero q
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, realOnCell_projection]
    using h i x

private theorem materialSlope_error {lam : Physical.Diagonal n}
    (hp : ∀ i, Physical.LatticePeriodic 1 (lam i))
    (hs : ∀ i, ContDiff ℝ ∞ (lam i)) (j : Fin n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : Fin n) (x : Physical.X n) (t : ℝ), t ≠ 0 →
      |materialSlope lam j t i x-materialPartial lam j i x| ≤ K*|t| := by
  let d := materialPartial lam j
  obtain ⟨K,hK,hL⟩ := directional_lipschitz_periodic d (materialPartial_periodic hp j)
    (fun i => (materialPartial_smooth hs j i).of_le (WithTop.coe_le_coe.mpr le_top))
  refine ⟨K,hK,fun i x t ht => ?_⟩
  let e := Floquet.axisVector j
  let f (s : ℝ) := lam i (x+s • e)
  let g (s : ℝ) := f s-s*d i x
  have hf (s : ℝ) : HasDerivAt f (d i (x+s • e)) s := by
    have hpath : HasDerivAt (fun r : ℝ => x+r • e) e s := by
      simpa only [id_eq, one_smul] using (((hasDerivAt_id s).smul_const e).const_add x)
    exact (((hs i).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s hpath
  have hg (s : ℝ) : HasDerivAt g (d i (x+s • e)-d i x) s :=
    (hf s).sub (by simpa only [one_mul] using (hasDerivAt_id s).mul_const (d i x))
  have hder (s : ℝ) (hs' : s ∈ Icc (-|t|) |t|) : ‖deriv g s‖ ≤ K*|t| := by
    rw [(hg s).deriv, Real.norm_eq_abs]
    exact (hL i j x s).trans (mul_le_mul_of_nonneg_left (abs_le.mpr hs') hK)
  have h0 : (0 : ℝ) ∈ Icc (-|t|) |t| := ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  have ht' : t ∈ Icc (-|t|) |t| := abs_le.mp le_rfl
  have he := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Icc (-|t|) |t|)
    (fun s _ => (hg s).differentiableAt) hder (convex_Icc _ _) h0 ht'
  have hdiff : |lam i (x+t • e)-lam i x-t*d i x| ≤ K*|t| *|t| := by
    rw [show g t - g 0 = lam i (x+t • e)-lam i x-t*d i x by simp [g,f]; ring,
      Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at he
    exact he
  change |t⁻¹*(lam i (x+t • e)-lam i x)-d i x| ≤ _
  rw [show t⁻¹*(lam i (x+t • e)-lam i x)-d i x =
      t⁻¹*(lam i (x+t • e)-lam i x-t*d i x) by field_simp [ht]]
  rw [abs_mul, abs_inv]
  calc
    _ ≤ |t|⁻¹*(K*|t| *|t|) :=
      mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (abs_nonneg _))
    _ = _ := by field_simp [(abs_pos.mpr ht).ne']

private theorem slowMaterial_commutator_identity {lam : Physical.Diagonal n}
    (hp : ∀ i, Physical.LatticePeriodic 1 (lam i)) (hc : ∀ i, Continuous (lam i))
    (j : Fin n) (t : ℝ) (u : Electric n) :
    cellDifference j t (slowMaterial lam hc hp u) -
        slowMaterial lam hc hp (cellDifference j t u) =
      slowMaterial (materialSlope lam j t) (materialSlope_continuous hc j t)
        (materialSlope_periodic hp j t) (cellTranslate (cellOffset j t) u) := by
  let F := cellFourier n (Fin n)
  let A := slowMaterial lam hc hp
  let a (i : Fin n) := realOnCell (hp i) (hc i)
  let s := cellOffset j t
  let V := cellTranslate s u
  let W := slowMaterial (materialSlope lam j t) (materialSlope_continuous hc j t)
    (materialSlope_periodic hp j t) V
  have hlin : cellDifference j t (A u)-A (cellDifference j t u) =
      (t : ℂ)⁻¹ • (cellTranslate s (A u)-A V) := by
    simp only [cellDifference, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, map_smul, map_sub, V,s,smul_sub]
    abel
  change cellDifference j t (A u)-A (cellDifference j t u) = W
  rw [hlin]
  apply F.injective
  rw [map_smul,map_sub]
  apply Lp.ext
  have hshift : ∀ᵐ q ∂volume, ∀ i, F (A u) (q+s) i = (a i (q+s) : ℂ)*F u (q+s) i :=
    (measurePreserving_add_right (volume : Measure (Torus n)) s).quasiMeasurePreserving.tendsto_ae.eventually
      (slowMaterial_rep lam hc hp u)
  let X := F (cellTranslate s (A u))
  let Y := F (A V)
  change ∀ᵐ q ∂volume, ((t : ℂ)⁻¹ • (X-Y)) q = F W q
  filter_upwards [Lp.coeFn_smul ((t : ℂ)⁻¹) (X-Y), Lp.coeFn_sub X Y,
    cellTranslate_ae s (A u), cellTranslate_ae s u, hshift, slowMaterial_rep lam hc hp V,
    slowMaterial_rep (materialSlope lam j t) (materialSlope_continuous hc j t)
      (materialSlope_periodic hp j t) V] with q hsm hsub hx hv htr hy hw
  apply PiLp.ext
  intro i
  rw [hsm,Pi.smul_apply,hsub,Pi.sub_apply,PiLp.smul_apply,PiLp.sub_apply]
  change (t : ℂ)⁻¹*(F (cellTranslate s (A u)) q i-F (A V) q i) = F W q i
  rw [hx,htr i,show F (A V) q i = _ from hy i,show F W q i = _ from hw i]
  have hv' : F V q = F u (q+s) := hv
  rw [← hv', ← sub_mul]
  obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective one_ne_zero q
  have hp' : Smooth.cellProjection 1 x+s =
      Smooth.cellProjection 1 (x+t • Floquet.axisVector j) :=
    (cellProjection_offset x j t).symm
  simp only [F,a,hp',realOnCell_projection,materialSlope,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_inv,mul_assoc]

private theorem tendsto_shift_electric {u : Electric n} (hu : CellH1 u) (j : Fin n) :
    Tendsto (fun t => cellTranslate (cellOffset j t) u) (𝓝[≠] (0 : ℝ)) (𝓝 u) := by
  have heq : (fun t => (t : ℂ) • cellDifference j t u) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun t => cellTranslate (cellOffset j t) u-u) := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with t ht
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [cellDifference,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply,smul_smul,mul_inv_cancel₀ ht',one_smul]
  have hscalar : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hzero : Tendsto (fun t => cellTranslate (cellOffset j t) u-u) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_smul] using (hscalar.smul (tendsto_cellDifference_cellDerivative hu j)).congr' heq
  simpa only [sub_add_cancel,zero_add] using hzero.add (tendsto_const_nhds (x := u))

private def smoothDiagonalOperators (n : ℕ) : Set (Electric n →L[ℂ] Electric n) :=
  {A | ∃ (lam : Physical.Diagonal n) (hp : ∀ i, Physical.LatticePeriodic 1 (lam i))
      (hs : ∀ i, ContDiff ℝ ∞ (lam i)),
    A = slowMaterial lam (fun i => (hs i).continuous) hp}

private theorem smoothDiagonal_commutator (lam : Physical.Diagonal n)
    (hp : ∀ i, Physical.LatticePeriodic 1 (lam i)) (hc : ∀ i, ContDiff ℝ 1 (lam i)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : Fin n) (t : ℝ), t ≠ 0 → ∀ u : Electric n,
      ‖cellDifference j t (slowMaterial lam (fun i => (hc i).continuous) hp u) -
         slowMaterial lam (fun i => (hc i).continuous) hp (cellDifference j t u)‖ ≤ K*‖u‖ := by
  obtain ⟨K,hK,hLip⟩ := directional_lipschitz_periodic lam hp hc
  refine ⟨K,hK,fun j t ht u => ?_⟩
  let A := slowMaterial lam (fun i => (hc i).continuous) hp
  let a (i : Fin n) (q : Torus n) := realOnCell (hp i) (hc i).continuous q
  apply diagonal_difference_bound_of_representation A a
    (slowMaterial_rep lam (fun i => (hc i).continuous) hp) hK j t ht _ u
  intro i q
  obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective one_ne_zero q
  rw [← cellProjection_offset]
  simpa only [a,realOnCell_projection] using hLip i j x t

private theorem smoothDiagonal_weak_product_rule : CellProductRule (smoothDiagonalOperators n) := by
  rintro A ⟨lam,hp,hs,rfl⟩
  let hc (i : Fin n) := (hs i).continuous
  let A := slowMaterial lam hc hp
  let d (j : Fin n) := materialPartial lam j
  let hd (j i : Fin n) := materialPartial_smooth hs j i
  let pd (j i : Fin n) := materialPartial_periodic hp j i
  let D (j : Fin n) := slowMaterial (d j) (fun i => (hd j i).continuous) (pd j)
  refine ⟨D, fun j => ⟨d j,pd j,hd j,rfl⟩, fun u hu => ?_⟩
  obtain ⟨K,hK,hcomm⟩ := smoothDiagonal_commutator lam hp
    (fun i => (hs i).of_le (WithTop.coe_le_coe.mpr le_top))
  have hAu : CellH1 (A u) := by
    apply cellH1_of_diff_bound
    intro j
    obtain ⟨B,hB,hB'⟩ := cellH1_diff_bound hu j
    refine ⟨‖A‖*B+K*‖u‖, by positivity, fun t ht => ?_⟩
    calc
      _ = ‖A (cellDifference j t u) + (cellDifference j t (A u)-A (cellDifference j t u))‖ := by
        congr 1
        abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB' t ht) (norm_nonneg _))) (hcomm j t ht u))
  refine ⟨hAu,fun j => ?_⟩
  obtain ⟨L,hL,herr⟩ := materialSlope_error hp hs j
  let V (t : ℝ) := cellTranslate (cellOffset j t) u
  let S (t : ℝ) := slowMaterial (materialSlope lam j t) (materialSlope_continuous hc j t)
    (materialSlope_periodic hp j t)
  have hrem : Tendsto (fun t => S t (V t)-D j (V t)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have hbound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖S t (V t)-D j (V t)‖ ≤ L*|t| *‖u‖ := by
      filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with t ht
      have ht' : t ≠ 0 := ht
      have hb := slowMaterial_dist_bound (materialSlope lam j t) (d j)
        (materialSlope_periodic hp j t) (pd j) (materialSlope_continuous hc j t)
        (fun i => (hd j i).continuous) (K := L*|t|) (by positivity) (fun i x => herr i x t ht') (V t)
      simpa only [S,D,V,norm_cellTranslate] using hb
    have hlim : Tendsto (fun t : ℝ => L*|t| *‖u‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => L*|t| *‖u‖) := by fun_prop
      simpa only [abs_zero,mul_zero,zero_mul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim
  have hdlim : Tendsto (fun t => D j (V t)) (𝓝[≠] (0 : ℝ)) (𝓝 (D j u)) :=
    ((D j).continuous.tendsto _).comp (tendsto_shift_electric hu j)
  have hslim : Tendsto (fun t => S t (V t)) (𝓝[≠] (0 : ℝ)) (𝓝 (D j u)) := by
    simpa only [sub_add_cancel,zero_add] using hrem.add hdlim
  have halim : Tendsto (fun t => A (cellDifference j t u)) (𝓝[≠] (0 : ℝ))
      (𝓝 (A (cellDerivative hu j))) :=
    (A.continuous.tendsto _).comp (tendsto_cellDifference_cellDerivative hu j)
  have hsum : Tendsto (fun t => cellDifference j t (A u)) (𝓝[≠] (0 : ℝ))
      (𝓝 (A (cellDerivative hu j)+D j u)) := by
    refine (halim.add hslim).congr' (Eventually.of_forall fun t => ?_)
    have h := slowMaterial_commutator_identity hp hc j t u
    change cellDifference j t (A u)-A (cellDifference j t u) = S t (V t) at h
    change A (cellDifference j t u) + S t (V t) = cellDifference j t (A u)
    rw [← h]
    abel
  exact tendsto_nhds_unique (tendsto_cellDifference_cellDerivative hAu j) hsum

/-- Smooth positive physical diagonal coefficients give all integer Sobolev
orders of both fields in an actual positive-energy weak cell pair. -/
theorem cellSobolev_of_smooth_diagonal_pair (lam : Physical.Diagonal n)
    (hp : ∀ i, Physical.LatticePeriodic 1 (lam i)) (hs : ∀ i, ContDiff ℝ ∞ (lam i))
    {m z : ℝ} (hm : 0 < m) (hmin : ∀ i x, m ≤ lam i x) (hz : z ≠ 0)
    {k : Symbol.Wavevector n} {B : Magnetic n} {E : Electric n}
    (h : Pair k (slowMaterial lam (fun i => (hs i).continuous) hp) z B E) (r : ℕ) :
    CellSobolev r B ∧ CellSobolev r E := by
  let A := slowMaterial lam (fun i => (hs i).continuous) hp
  let a (i : Fin n) (q : Torus n) := realOnCell (hp i) (hs i).continuous q
  have hrep := slowMaterial_rep lam (fun i => (hs i).continuous) hp
  have hpos : ∀ u, m*‖u‖^2 ≤ (inner ℂ u (A u)).re := by
    apply diagonal_quadratic_of_representation A a hrep
    apply ae_of_all
    intro q i
    obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective one_ne_zero q
    simpa only [a,realOnCell_projection] using hmin i x
  obtain ⟨K,hK,hcomm⟩ := smoothDiagonal_commutator lam hp
    (fun i => (hs i).of_le (WithTop.coe_le_coe.mpr le_top))
  have hA : A ∈ smoothDiagonalOperators n := ⟨lam,hp,hs,rfl⟩
  exact cellSobolev_of_closed_system smoothDiagonal_weak_product_rule hA hm hK hpos hcomm r
    (pair_closed hz h) (by simpa only [add_zero] using h.1)
    (by simpa only [add_zero] using h.2) (cellSobolev_zero r) (cellSobolev_zero r)

end MaxwellND.Cell
