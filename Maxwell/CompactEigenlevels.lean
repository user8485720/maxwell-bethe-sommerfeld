import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Variational eigenlevels of positive compact operators -/

noncomputable section

namespace Maxwell

open Filter Set Metric
open scoped Topology InnerProductSpace

section NormAttainment

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem unit_rayleigh_le_norm (K : H →L[ℂ] H) {x : H} (hx : ‖x‖ = 1) :
    K.reApplyInnerSelf x ≤ ‖K‖ := by
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  calc
    (inner ℂ (K x) x).re ≤ ‖inner ℂ (K x) x‖ := Complex.re_le_norm _
    _ ≤ ‖K x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ ‖K‖ := by simpa only [hx, mul_one] using K.le_opNorm x

private theorem norm_le_of_unit_rayleigh_le (K : H →L[ℂ] H) (hK : K.IsPositive)
    {r : ℝ} (hr : 0 ≤ r) (hq : ∀ x : H, ‖x‖ = 1 → K.reApplyInnerSelf x ≤ r) : ‖K‖ ≤ r := by
  apply (CStarAlgebra.norm_le_iff_le_algebraMap K hr
    ((ContinuousLinearMap.nonneg_iff_isPositive K).mpr hK)).2
  apply (ContinuousLinearMap.le_def _ _).2
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨
    (IsSelfAdjoint.algebraMap (H →L[ℂ] H) (.all r)).sub hK.isSelfAdjoint, fun x => ?_⟩
  have hscale : K.reApplyInnerSelf x ≤ r * ‖x‖ ^ 2 := by
    by_cases hx : x = 0
    · simp [hx, ContinuousLinearMap.reApplyInnerSelf_apply]
    have hx₀ : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
    let y := (‖x‖ : ℂ)⁻¹ • x
    have hy : ‖y‖ = 1 := by
      rw [show ‖y‖ = ‖(‖x‖ : ℂ)⁻¹‖ * ‖x‖ from norm_smul _ _, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hv : (‖x‖ : ℂ) • y = x := by simp [y, smul_smul, hx₀]
    calc
      K.reApplyInnerSelf x = ‖x‖ ^ 2 * K.reApplyInnerSelf y := by
        conv_lhs => rw [← hv, ContinuousLinearMap.reApplyInnerSelf_smul, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ r * ‖x‖ ^ 2 := by
        rw [mul_comm r]
        exact mul_le_mul_of_nonneg_left (hq y hy) (sq_nonneg _)
  change 0 ≤ (inner ℂ ((r : ℂ) • x - K x) x).re
  rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal,
    Complex.sub_re, Complex.re_ofReal_mul,
    show (inner ℂ x x).re = ‖x‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) x]
  exact sub_nonneg.mpr hscale

/-- The positive operator norm is the supremum of the quadratic form on the unit sphere. -/
theorem norm_eq_sSup_unit_rayleigh [Nontrivial H] (K : H →L[ℂ] H) (hK : K.IsPositive) :
    ‖K‖ = sSup (K.reApplyInnerSelf '' sphere (0 : H) 1) := by
  let S := K.reApplyInnerSelf '' sphere (0 : H) 1
  have hS : S.Nonempty := by
    obtain ⟨x⟩ := NormedSpace.sphere_nonempty_rclike ℂ (E := H) (by norm_num : (0 : ℝ) ≤ 1)
    exact ⟨_, ⟨x.val, x.property, rfl⟩⟩
  have hb : ‖K‖ ∈ upperBounds S := by
    rintro _ ⟨x, hx, rfl⟩
    exact unit_rayleigh_le_norm K (mem_sphere_zero_iff_norm.mp hx)
  have hbdd : BddAbove S := ⟨_, hb⟩
  refine le_antisymm (norm_le_of_unit_rayleigh_le K hK ?_ ?_) (csSup_le hS hb)
  · obtain ⟨_, ⟨x, hx, rfl⟩⟩ := hS
    exact (hK.re_inner_nonneg_left x).trans (le_csSup hbdd ⟨x, hx, rfl⟩)
  · exact fun x hx => le_csSup hbdd ⟨x, mem_sphere_zero_iff_norm.mpr hx, rfl⟩

/-- A nonzero compact positive operator on a complex Hilbert space attains its norm
at a unit eigenvector. -/
theorem exists_unit_eigenvector_norm_of_compact_positive [Nontrivial H]
    (K : H →L[ℂ] H) (hK : IsCompactOperator K) (hpos : K.IsPositive) (hne : K ≠ 0) :
    ∃ u : H, ‖u‖ = 1 ∧ K u = (‖K‖ : ℂ) • u := by
  let S := K.reApplyInnerSelf '' sphere (0 : H) 1
  have hS : S.Nonempty := by
    obtain ⟨x⟩ := NormedSpace.sphere_nonempty_rclike ℂ (E := H) (by norm_num : (0 : ℝ) ≤ 1)
    exact ⟨_, ⟨x.val, x.property, rfl⟩⟩
  have hb : BddAbove S := ⟨‖K‖, by
    rintro _ ⟨x, hx, rfl⟩
    exact unit_rayleigh_le_norm K (mem_sphere_zero_iff_norm.mp hx)⟩
  obtain ⟨s, _, hlim, hs⟩ := exists_seq_tendsto_sSup hS hb
  have hlim' : Tendsto s atTop (𝓝 ‖K‖) := by
    rw [norm_eq_sSup_unit_rayleigh K hpos]
    exact hlim
  choose x hx hxs using hs
  have hx1 (n : ℕ) : ‖x n‖ = 1 := mem_sphere_zero_iff_norm.mp (hx n)
  have hnorm : (‖K‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
  let d (n : ℕ) := K (x n) - (‖K‖ : ℂ) • x n
  have hbound (n : ℕ) : ‖d n‖ ^ 2 ≤ 2 * ‖K‖ * (‖K‖ - s n) := by
    have hn : ‖K (x n)‖ ≤ ‖K‖ := by simpa only [hx1, mul_one] using K.le_opNorm (x n)
    have hn2 := (sq_le_sq₀ (norm_nonneg (K (x n))) (norm_nonneg K)).2 hn
    change ‖K (x n) - (‖K‖ : ℂ) • x n‖ ^ 2 ≤ _
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg K), hx1, mul_one]
    change ‖K (x n)‖ ^ 2 - 2 * ((‖K‖ : ℂ) * inner ℂ (K (x n)) (x n)).re + ‖K‖ ^ 2 ≤ _
    rw [Complex.re_ofReal_mul]
    change ‖K (x n)‖ ^ 2 - 2 * (‖K‖ * K.reApplyInnerSelf (x n)) + ‖K‖ ^ 2 ≤ _
    rw [hxs n]
    nlinarith
  have hgap : Tendsto (fun n => 2 * ‖K‖ * (‖K‖ - s n)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, mul_zero] using ((tendsto_const_nhds (x := ‖K‖)).sub hlim').const_mul (2 * ‖K‖)
  have hsquares : Tendsto (fun n => ‖d n‖ ^ 2) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun _ => sq_nonneg _) hbound hgap
  have hd : Tendsto d atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have hh := (Real.continuous_sqrt.tendsto 0).comp hsquares
    change Tendsto (fun n => Real.sqrt (‖d n‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at hh
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh
  let C := closure (K '' closedBall (0 : H) 1)
  have hc : IsCompact C := hK.isCompact_closure_image_closedBall (f := K.toLinearMap) 1
  have hxc (n : ℕ) : K (x n) ∈ C :=
    subset_closure ⟨x n, by simp [Metric.mem_closedBall, hx1], rfl⟩
  obtain ⟨p, _, σ, hσ, hp⟩ := hc.tendsto_subseq hxc
  have hh := hp.sub (hd.comp hσ.tendsto_atTop)
  have hp' : Tendsto (fun n => (‖K‖ : ℂ) • x (σ n)) atTop (𝓝 p) := by
    change Tendsto (fun n => K (x (σ n)) - d (σ n)) atTop (𝓝 (p - 0)) at hh
    simpa only [d, sub_sub_cancel, sub_zero] using hh
  let u := (‖K‖ : ℂ)⁻¹ • p
  have hu : Tendsto (fun n => x (σ n)) atTop (𝓝 u) := by
    simpa only [u, smul_smul, inv_mul_cancel₀ hnorm, one_smul] using
      hp'.const_smul (‖K‖ : ℂ)⁻¹
  have hu1 : ‖u‖ = 1 := tendsto_nhds_unique hu.norm (by simpa only [hx1] using tendsto_const_nhds)
  have hKu : K u = p := tendsto_nhds_unique ((K.continuous.tendsto u).comp hu) hp
  refine ⟨u, hu1, hKu.trans ?_⟩
  simp [u, smul_smul, hnorm]

end NormAttainment

section Complements

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- On a nonzero closed invariant subspace, an injective compact positive operator
has a positive extremal eigenvalue, and its eigenvalue bounds the restricted norm. -/
theorem exists_unit_eigenvector_on_invariant_subspace
    (K : H →L[ℂ] H) (hK : IsCompactOperator K) (hpos : K.IsPositive)
    (hinj : Function.Injective K) (U : Submodule ℂ H) [CompleteSpace U] [Nontrivial U]
    (hU : ∀ x ∈ U, K x ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∃ u ∈ U, ‖u‖ = 1 ∧ K u = (r : ℂ) • u ∧
      ∀ x ∈ U, ‖K x‖ ≤ r * ‖x‖ := by
  let R : U →L[ℂ] U :=
    (K.comp U.subtypeL).codRestrict U (fun x => hU x x.property)
  have hclosed : IsClosed (U : Set H) := (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed
  have hc : IsCompactOperator R :=
    (hK.comp_clm U.subtypeL).codRestrict (fun x => hU x x.property) hclosed
  have hp : R.IsPositive := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · exact hpos.inner_left_eq_inner_right x.val y.val
    · exact hpos.re_inner_nonneg_left x.val
  have hn : R ≠ 0 := by
    intro hz
    obtain ⟨u, hu⟩ := exists_ne (0 : U)
    have h : R u = 0 := by simp [hz]
    have he : K u.val = K 0 := by
      have hh : K u.val = 0 := congrArg Subtype.val h
      simpa only [map_zero] using hh
    exact hu (Subtype.ext (hinj he))
  obtain ⟨u, hu, he⟩ := exists_unit_eigenvector_norm_of_compact_positive R hc hp hn
  have hnr : ‖R‖ ≠ 0 := by
    intro hz
    apply hn
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.zero_apply]
    have hx : ‖R x‖ ≤ 0 := by simpa only [hz, zero_mul] using R.le_opNorm x
    exact norm_eq_zero.mp (le_antisymm hx (norm_nonneg _))
  have hnorm : 0 < ‖R‖ := lt_of_le_of_ne (norm_nonneg R) (Ne.symm hnr)
  refine ⟨‖R‖, hnorm, u.val, u.property, hu, congrArg Subtype.val he, ?_⟩
  exact fun x hx => R.le_opNorm ⟨x, hx⟩

omit [CompleteSpace H] in
/-- The orthogonal complement of a span of eigenvectors is invariant. -/
theorem orthogonal_eigenvectors_invariant (K : H →L[ℂ] H) (hK : K.IsSymmetric)
    (s : Set H) (hs : ∀ v ∈ s, ∃ r : ℝ, K v = (r : ℂ) • v) :
    ∀ x ∈ (Submodule.span ℂ s)ᗮ, K x ∈ (Submodule.span ℂ s)ᗮ := by
  let V := Submodule.span ℂ s
  have hv : V ≤ V.comap K.toLinearMap := Submodule.span_le.mpr (fun y hy => by
    obtain ⟨r, hr⟩ := hs y hy
    change K y ∈ V
    rw [hr]
    exact V.smul_mem _ (Submodule.subset_span hy))
  intro x hx
  apply (V.mem_orthogonal (K x)).mpr
  intro y hy
  have he : inner ℂ (K y) x = inner ℂ y (K x) := hK y x
  exact he.symm.trans ((V.mem_orthogonal x).mp hx (K y) (hv hy))

theorem exists_unit_eigenvector_after_finite_prefix
    (K : H →L[ℂ] H) (hK : IsCompactOperator K) (hpos : K.IsPositive)
    (hinj : Function.Injective K) (hinf : ¬ FiniteDimensional ℂ H)
    (s : Finset H) (hs : ∀ v ∈ s, ∃ r : ℝ, K v = (r : ℂ) • v) :
    ∃ r : ℝ, 0 < r ∧ ∃ u ∈ (Submodule.span ℂ (s : Set H))ᗮ, ‖u‖ = 1 ∧
      K u = (r : ℂ) • u ∧ ∀ x ∈ (Submodule.span ℂ (s : Set H))ᗮ, ‖K x‖ ≤ r * ‖x‖ := by
  let V := Submodule.span ℂ (s : Set H)
  letI : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ s.finite_toSet
  have hne : Vᗮ ≠ ⊥ := by
    intro he
    have hv : V = ⊤ := V.orthogonal_eq_bot_iff.mp he
    have htop : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := hv ▸ (inferInstance : FiniteDimensional ℂ V)
    letI := htop
    exact hinf (FiniteDimensional.of_surjective Submodule.topEquiv.toLinearMap
      Submodule.topEquiv.surjective)
  letI : Nontrivial Vᗮ := Submodule.nontrivial_iff_ne_bot.mpr hne
  exact exists_unit_eigenvector_on_invariant_subspace K hK hpos hinj Vᗮ
    (orthogonal_eigenvectors_invariant K hpos.isSymmetric (s : Set H) hs)

private structure EigenPrefix (K : H →L[ℂ] H) where
  vectors : Finset H
  eigen : ∀ u ∈ vectors, ∃ r : ℝ, K u = (r : ℂ) • u

private structure EigenStep (K : H →L[ℂ] H) (p : EigenPrefix K) where
  level : ℝ
  vector : H
  positive : 0 < level
  orthogonal : vector ∈ (Submodule.span ℂ (p.vectors : Set H))ᗮ
  unit : ‖vector‖ = 1
  eigen : K vector = (level : ℂ) • vector
  bound : ∀ x ∈ (Submodule.span ℂ (p.vectors : Set H))ᗮ, ‖K x‖ ≤ level * ‖x‖

private def chooseEigenStep (K : H →L[ℂ] H) (hK : IsCompactOperator K) (hpos : K.IsPositive)
    (hinj : Function.Injective K) (hinf : ¬ FiniteDimensional ℂ H) (p : EigenPrefix K) :
    EigenStep K p := Classical.choice (by
  obtain ⟨r, hr, u, hmem, hu, he, hb⟩ :=
    exists_unit_eigenvector_after_finite_prefix K hK hpos hinj hinf p.vectors p.eigen
  exact ⟨⟨r, u, hr, hmem, hu, he, hb⟩⟩)

private def eigenPrefix {K : H →L[ℂ] H} (next : ∀ p : EigenPrefix K, EigenStep K p) :
    ℕ → EigenPrefix K := by
  classical
  exact Nat.rec ⟨∅, by simp⟩ fun _ p =>
    ⟨insert (next p).vector p.vectors, by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact ⟨(next p).level, (next p).eigen⟩
      · exact p.eigen u hu⟩

omit [CompleteSpace H] in
private theorem eigenPrefix_eq {K : H →L[ℂ] H} (next : ∀ p : EigenPrefix K, EigenStep K p) (n : ℕ) :
    haveI := Classical.decEq H
    (eigenPrefix next n).vectors =
      (Finset.range n).image (fun m => (next (eigenPrefix next m)).vector) := by
  classical
  induction n with
  | zero => simp [eigenPrefix]
  | succ n ih =>
    change insert (next (eigenPrefix next n)).vector (eigenPrefix next n).vectors =
      (Finset.range (n+1)).image _
    rw [Finset.range_add_one, Finset.image_insert, ih]

/-- Successive maxima on the orthogonal complements of the previous eigenvectors
give decreasing positive eigenlevels and sharp operator norm bounds. -/
theorem exists_ordered_compact_eigenvectors
    (K : H →L[ℂ] H) (hK : IsCompactOperator K) (hpos : K.IsPositive)
    (hinj : Function.Injective K) (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ (levels : ℕ → ℝ) (u : ℕ → H), (∀ n, 0 < levels n) ∧ Antitone levels ∧ Orthonormal ℂ u ∧
      (∀ n, K (u n) = (levels n : ℂ) • u n) ∧
      ∀ n x, (∀ m < n, inner ℂ (u m) x = 0) → ‖K x‖ ≤ levels n * ‖x‖ := by
  classical
  let next := chooseEigenStep K hK hpos hinj hinf
  let u (n : ℕ) := (next (eigenPrefix next n)).vector
  let levels (n : ℕ) := (next (eigenPrefix next n)).level
  have hunit (n : ℕ) : ‖u n‖ = 1 := (next (eigenPrefix next n)).unit
  have hEig (n : ℕ) : K (u n) = (levels n : ℂ) • u n := (next (eigenPrefix next n)).eigen
  have horth (m n : ℕ) (hmn : m < n) : inner ℂ (u m) (u n) = 0 := by
    apply Submodule.inner_right_of_mem_orthogonal _ (next (eigenPrefix next n)).orthogonal
    apply Submodule.subset_span
    rw [Finset.mem_coe, eigenPrefix_eq]
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hmn, rfl⟩
  have hb (n : ℕ) (x : H) (hx : ∀ m < n, inner ℂ (u m) x = 0) : ‖K x‖ ≤ levels n * ‖x‖ := by
    apply (next (eigenPrefix next n)).bound x
    let V := Submodule.span ℂ ((eigenPrefix next n).vectors : Set H)
    have hV : V ≤ (ℂ ∙ x)ᗮ := by
      apply Submodule.span_le.mpr
      intro y hy
      rw [Finset.mem_coe, eigenPrefix_eq] at hy
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hx m (Finset.mem_range.mp hm))
    exact (V.mem_orthogonal x).mpr fun y hy =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hV hy)
  have hp (n : ℕ) : 0 < levels n := (next (eigenPrefix next n)).positive
  refine ⟨levels, u, hp, ?_, ⟨hunit, ?_⟩, hEig, hb⟩
  · intro m n hmn
    have hh := hb m (u n) (fun j hj => horth j n (hj.trans_le hmn))
    rwa [hEig, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hp n).le, hunit, mul_one, mul_one] at hh
  · intro m n hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact horth m n hlt
    · exact inner_eq_zero_symm.mp (horth n m hgt)

omit [CompleteSpace H] in
private theorem eigenlevels_tendsto_zero
    (K : H →L[ℂ] H) (hK : IsCompactOperator K) {levels : ℕ → ℝ} {u : ℕ → H}
    (hpos : ∀ n, 0 < levels n) (hanti : Antitone levels) (hu : Orthonormal ℂ u)
    (he : ∀ n, K (u n) = (levels n : ℂ) • u n) : Tendsto levels atTop (𝓝 0) := by
  let C := closure (K '' closedBall (0 : H) 1)
  have hc : IsCompact C := hK.isCompact_closure_image_closedBall (f := K.toLinearMap) 1
  have hmem (n : ℕ) : K (u n) ∈ C :=
    subset_closure ⟨u n, by simp [Metric.mem_closedBall, hu.norm_eq_one], rfl⟩
  obtain ⟨p, _, σ, hσ, hp⟩ := hc.tendsto_subseq hmem
  have hp' : Tendsto (fun n => K (u (σ n))) atTop (𝓝 p) := hp
  have hpNext : Tendsto (fun n => K (u (σ (n+1)))) atTop (𝓝 p) :=
    hp'.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun n => ‖K (u (σ (n+1))) - K (u (σ n))‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hpNext.sub hp').norm
  have hk (n : ℕ) : ‖K (u n)‖ = levels n := by
    rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hpos n).le, hu.norm_eq_one, mul_one]
  have hdist (n : ℕ) : levels (σ n) ≤ ‖K (u (σ (n+1))) - K (u (σ n))‖ := by
    apply (sq_le_sq₀ (hpos (σ n)).le (norm_nonneg _)).mp
    have hne : σ (n+1) ≠ σ n := (hσ (Nat.lt_succ_self n)).ne'
    have hz : inner ℂ (K (u (σ (n+1)))) (K (u (σ n))) = 0 := by
      rw [he, he, inner_smul_left, inner_smul_right, hu.inner_eq_zero hne, mul_zero, mul_zero]
    rw [norm_sub_sq (𝕜 := ℂ), hz, hk, hk]
    have ha : levels (σ n) ^ 2 ≤ levels (σ (n+1)) ^ 2 + levels (σ n) ^ 2 :=
      le_add_of_nonneg_left (sq_nonneg _)
    simpa using ha
  have hsub : Tendsto (fun n => levels (σ n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hpos (σ n)).le) hdist hdiff
  have hinf := tendsto_atTop_ciInf hanti (show BddBelow (Set.range levels) from ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact (hpos n).le⟩)
  have hzero : (⨅ n, levels n) = 0 := tendsto_nhds_unique (hinf.comp hσ.tendsto_atTop) hsub
  simpa only [hzero] using hinf

/-- Compact positive injective operators on infinite-dimensional complex Hilbert
spaces have a complete, ordered Hilbert eigenbasis with eigenvalues tending to zero.
Each level is the operator norm on the complement of the previous basis vectors. -/
theorem exists_ordered_compact_eigenbasis
    (K : H →L[ℂ] H) (hK : IsCompactOperator K) (hpos : K.IsPositive)
    (hinj : Function.Injective K) (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ (levels : ℕ → ℝ) (u : HilbertBasis ℕ ℂ H), (∀ n, 0 < levels n) ∧ Antitone levels ∧
      Tendsto levels atTop (𝓝 0) ∧ (∀ n, K (u n) = (levels n : ℂ) • u n) ∧
      ∀ n x, (∀ m < n, inner ℂ (u m) x = 0) → ‖K x‖ ≤ levels n * ‖x‖ := by
  obtain ⟨levels, u, hp, hanti, hu, he, hb⟩ :=
    exists_ordered_compact_eigenvectors K hK hpos hinj hinf
  have hzero := eigenlevels_tendsto_zero K hK hp hanti hu he
  let V := Submodule.span ℂ (Set.range u)
  have hV : Vᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hbound (n : ℕ) : ‖K x‖ ≤ levels n * ‖x‖ :=
      hb n x fun m _ => (V.mem_orthogonal x).mp hx _ (Submodule.subset_span ⟨m, rfl⟩)
    have hz : Tendsto (fun n => levels n * ‖x‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using hzero.mul_const ‖x‖
    have hx0 : ‖K x‖ ≤ 0 := ge_of_tendsto' hz hbound
    have hk : K x = 0 := norm_eq_zero.mp (le_antisymm hx0 (norm_nonneg _))
    have hxzero : x = 0 := hinj (by simpa only [map_zero] using hk)
    rw [Submodule.mem_bot]
    exact hxzero
  let e := HilbertBasis.mkOfOrthogonalEqBot hu hV
  have heq : ⇑e = u := HilbertBasis.coe_mkOfOrthogonalEqBot hu hV
  exact ⟨levels, e, hp, hanti, hzero, by simpa only [heq] using he, by simpa only [heq] using hb⟩

end Complements

end Maxwell
