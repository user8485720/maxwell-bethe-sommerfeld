import Maxwell.Coercive
import Maxwell.Fiber
import Maxwell.Smoothing
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Norm stability for the compact transverse curl form -/

noncomputable section
namespace Maxwell

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-- Strong convergence of self-adjoint operators with one common compact set
containing their unit-ball images upgrades to operator-norm convergence. -/
theorem tendsto_of_collectively_compact_selfAdjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : ℕ → H →L[ℂ] H) (B : H →L[ℂ] H) (hA : ∀ n, IsSelfAdjoint (A n))
    (hB : IsSelfAdjoint B) (hstrong : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (B x)))
    (K : Set H) (hK : IsCompact K)
    (hAk : ∀ n x, ‖x‖ ≤ 1 → A n x ∈ K) (hBk : ∀ x, ‖x‖ ≤ 1 → B x ∈ K) :
    Tendsto A atTop (𝓝 B) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra! hbad
  obtain ⟨ι, hι, hindex⟩ := extraction_of_frequently_atTop (frequently_atTop.2 hbad)
  have hex (n : ℕ) : ∃ x : H, ‖x‖ = 1 ∧ ε / 2 < ‖(A (ι n) - B) x‖ := by
    by_contra! h
    have hb := ContinuousLinearMap.opNorm_le_of_unit_norm (f := A (ι n) - B) (half_pos hε).le h
    rw [← dist_eq_norm] at hb
    exact (not_le_of_gt (half_lt_self hε)) ((hindex n).trans hb)
  choose x hx hsep using hex
  let seq (n : ℕ) : H × H := (A (ι n) (x n), B (x n))
  have hmem (n : ℕ) : seq n ∈ K ×ˢ K := ⟨hAk _ _ (hx n).le, hBk _ (hx n).le⟩
  obtain ⟨p, _, σ, hσ, hlim⟩ := (hK.prod hK).tendsto_subseq hmem
  have hlim' : Tendsto (fun n => (A (ι (σ n)) - B) (x (σ n))) atTop (𝓝 (p.1 - p.2)) := by
    have h₁ := (continuous_fst.tendsto p).comp hlim
    have h₂ := (continuous_snd.tendsto p).comp hlim
    simpa only [ContinuousLinearMap.sub_apply, seq, Function.comp_apply] using h₁.sub h₂
  have heq : p.1 - p.2 = 0 := by
    apply ext_inner_left ℂ
    intro y
    rw [inner_zero_right]
    have hcont : Continuous (fun z : H => inner ℂ y z) := continuous_const.inner continuous_id
    have hlim_inner := (hcont.tendsto (p.1 - p.2)).comp hlim'
    have hfix : Tendsto (fun n => (A (ι (σ n)) - B) y) atTop (𝓝 0) := by
      have hc : Tendsto (fun _ : ℕ => B y) atTop (𝓝 (B y)) := tendsto_const_nhds
      simpa only [ContinuousLinearMap.sub_apply, sub_self, Function.comp_apply] using
        ((hstrong y).comp (hι.tendsto_atTop.comp hσ.tendsto_atTop)).sub hc
    have hinner (n : ℕ) :
        ‖inner ℂ y ((A (ι (σ n)) - B) (x (σ n)))‖ ≤ ‖(A (ι (σ n)) - B) y‖ := by
      have hsym : inner ℂ ((A (ι (σ n)) - B) y) (x (σ n)) =
          inner ℂ y ((A (ι (σ n)) - B) (x (σ n))) :=
        ((hA (ι (σ n))).sub hB).isSymmetric y (x (σ n))
      rw [← hsym]
      simpa only [hx, mul_one] using norm_inner_le_norm ((A (ι (σ n)) - B) y) (x (σ n))
    have hlim_zero : Tendsto (fun n => inner ℂ y ((A (ι (σ n)) - B) (x (σ n)))) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.2
      exact squeeze_zero (fun n => norm_nonneg _) hinner (by simpa only [norm_zero] using hfix.norm)
    exact tendsto_nhds_unique hlim_inner hlim_zero
  have hdist : Tendsto (fun n => ‖(A (ι (σ n)) - B) (x (σ n))‖) atTop (𝓝 0) := by
    simpa only [heq, norm_zero] using hlim'.norm
  exact (not_le_of_gt (half_pos hε)) (ge_of_tendsto' hdist fun n => (hsep (σ n)).le)

namespace Fiber

protected theorem TransverseCurl.sub {a : ℝ} {k : Wave} {u c v d : CellL2}
    (hu : TransverseCurl a k u c) (hv : TransverseCurl a k v d) :
    TransverseCurl a k (u - v) (c - d) := by
  intro n
  have hud := (hu n).1
  have hvd := (hv n).1
  constructor
  · unfold dot at hud hvd ⊢
    simp only [lp.coeFn_sub, Pi.sub_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib,
      hud, hvd, sub_self]
  · rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply, ← (hu n).2, ← (hv n).2]
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [curl, PiLp.sub_apply] <;> ring

/-- The magnetic cell inverse at `-1` expressed on its complete transverse
curl test domain in Fourier coordinates. Ambient components orthogonal to all
transverse fields are removed by the form. -/
def SolvesTransverseForm (a : ℝ) (k : Wave) (T : CellL2 →L[ℂ] CellL2) (u f : CellL2) : Prop :=
  ∃ c, TransverseCurl a k u c ∧ ∀ v d, TransverseCurl a k v d →
    inner ℂ v u + inner ℂ d (T c) = inner ℂ v f

def dotL (q : Wave) : Polarization →L[ℂ] ℂ :=
  ({ toFun := dot q
     map_add' := fun u v => by simp [dot, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
     map_smul' := fun z u => by
       simp only [dot, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
       apply Finset.sum_congr rfl
       intro j _
       ring } : Polarization →ₗ[ℂ] ℂ).toContinuousLinearMap

/-- The curl symbol on a single complex polarization. -/
def curlL (q : Wave) : Polarization →L[ℂ] Polarization :=
  ({ toFun := curl q
     map_add' := fun u v => by
       apply PiLp.ext
       intro j
       fin_cases j <;> simp [curl, PiLp.add_apply] <;> ring
     map_smul' := fun z u => by
       apply PiLp.ext
       intro j
       fin_cases j <;> simp [curl, PiLp.smul_apply, smul_eq_mul] <;> ring } :
    Polarization →ₗ[ℂ] Polarization).toContinuousLinearMap

/-- Evaluation at a reciprocal lattice index. -/
def modeL (n : Lattice) : CellL2 →L[ℂ] Polarization :=
  ({ toFun := fun u => u n, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
    CellL2 →ₗ[ℂ] Polarization).mkContinuous 1
      (fun u => by simpa using lp.norm_apply_le_norm (by norm_num) u n)

private def transverseGraph (a : ℝ) (k : Wave) : Submodule ℂ (WithLp 2 (CellL2 × CellL2)) where
  carrier := {v | TransverseCurl a k v.fst v.snd}
  zero_mem' := fun n => ⟨(dotL (wave a k n)).map_zero, (curlL (wave a k n)).map_zero⟩
  add_mem' := by
    intro p q hp hq n
    change dotL (wave a k n) (p.fst n + q.fst n) = 0 ∧
      curlL (wave a k n) (p.fst n + q.fst n) = p.snd n + q.snd n
    exact ⟨by rw [map_add]; exact (congrArg₂ (· + ·) (hp n).1 (hq n).1).trans (add_zero _),
      by rw [map_add]; exact congrArg₂ (· + ·) (hp n).2 (hq n).2⟩
  smul_mem' := by
    intro z p hp n
    change dotL (wave a k n) (z • p.fst n) = 0 ∧
      curlL (wave a k n) (z • p.fst n) = z • p.snd n
    exact ⟨by rw [map_smul]; exact (congrArg (z • ·) (hp n).1).trans (smul_zero _),
      by rw [map_smul]; exact congrArg (z • ·) (hp n).2⟩

private theorem isClosed_transverseGraph (a : ℝ) (k : Wave) :
    IsClosed (↑(transverseGraph a k) : Set (WithLp 2 (CellL2 × CellL2))) := by
  change IsClosed {p : WithLp 2 (CellL2 × CellL2) | ∀ n,
    dotL (wave a k n) (modeL n p.fst) = 0 ∧ curlL (wave a k n) (modeL n p.fst) = modeL n p.snd}
  simp only [Set.setOf_forall, Set.setOf_and]
  refine isClosed_iInter fun n => (isClosed_eq ?_ continuous_const).inter (isClosed_eq ?_ ?_)
  · exact (dotL (wave a k n)).continuous.comp ((modeL n).continuous.comp (WithLp.fstL 2 ℂ _ _).continuous)
  · exact (curlL (wave a k n)).continuous.comp ((modeL n).continuous.comp (WithLp.fstL 2 ℂ _ _).continuous)
  · exact (modeL n).continuous.comp (WithLp.sndL 2 ℂ _ _).continuous

private abbrev TransverseGraphSpace (a : ℝ) (k : Wave) := ↥(transverseGraph a k)

private instance (a : ℝ) (k : Wave) : CompleteSpace (TransverseGraphSpace a k) :=
  (isClosed_transverseGraph a k).completeSpace_coe

private theorem exists_abstract_form_solution {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J D : V →L[ℂ] H) (hnorm : ∀ u, ‖u‖ ^ 2 = ‖J u‖ ^ 2 + ‖D u‖ ^ 2)
    (T : H →L[ℂ] H) {b : ℝ} (hb : 0 < b) (hT : ∀ c, b * ‖c‖ ^ 2 ≤ (inner ℂ c (T c)).re) :
    ∃ R : H →L[ℂ] V, ∀ f v, inner ℂ (J v) (J (R f)) + inner ℂ (D v) (T (D (R f))) =
      inner ℂ (J v) f := by
  let A : V →L[ℂ] V := J.adjoint.comp J + D.adjoint.comp (T.comp D)
  have hform (v u : V) : inner ℂ v (A u) = inner ℂ (J v) (J u) + inner ℂ (D v) (T (D u)) := by
    simp only [A, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, inner_add_right,
      ContinuousLinearMap.adjoint_inner_right]
  have hcoer (u : V) : min 1 b * ‖u‖ ^ 2 ≤ (inner ℂ u (A u)).re := by
    have hself : (inner ℂ (J u) (J u)).re = ‖J u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hform, Complex.add_re, hnorm u, hself, mul_add]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_right (min_le_left 1 b) (sq_nonneg ‖J u‖))
      ((mul_le_mul_of_nonneg_right (min_le_right 1 b) (sq_nonneg ‖D u‖)).trans (hT _))
  have hmin : 0 < min 1 b := lt_min zero_lt_one hb
  have h_ker : A.ker = ⊥ := LinearMap.ker_eq_bot'.2 fun u hu => by
    by_contra hn
    have e := hcoer u
    change A u = 0 at hu
    rw [hu, inner_zero_right, Complex.zero_re] at e
    exact (not_lt_of_ge e) (mul_pos hmin (sq_pos_of_pos (norm_pos_iff.mpr hn)))
  have h_range : A.range = ⊤ := LinearMap.range_eq_top.2 (surjective_of_re_inner_coercive A hmin hcoer)
  let B := (ContinuousLinearEquiv.ofBijective A h_ker h_range).symm
  refine ⟨B.toContinuousLinearMap.comp J.adjoint, fun f v => ?_⟩
  let u := B (J.adjoint f)
  have hu : A u = J.adjoint f := ContinuousLinearEquiv.ofBijective_apply_symm_apply _ _ _ _
  have e := hform v u
  rw [hu, ContinuousLinearMap.adjoint_inner_right] at e
  exact e.symm

/-- A bounded coercive cell coefficient yields a bounded solution operator for
the full transverse curl variational equation. -/
theorem exists_transverse_form_inverse (a : ℝ) (k : Wave) (T : CellL2 →L[ℂ] CellL2)
    {b : ℝ} (hb : 0 < b) (hT : ∀ c, b * ‖c‖ ^ 2 ≤ (inner ℂ c (T c)).re) :
    ∃ R : CellL2 →L[ℂ] CellL2, ∀ f, SolvesTransverseForm a k T (R f) f := by
  let V := TransverseGraphSpace a k
  let J : V →L[ℂ] CellL2 := (WithLp.fstL 2 ℂ _ _).comp (transverseGraph a k).subtypeL
  let D : V →L[ℂ] CellL2 := (WithLp.sndL 2 ℂ _ _).comp (transverseGraph a k).subtypeL
  have hnorm (u : V) : ‖u‖ ^ 2 = ‖J u‖ ^ 2 + ‖D u‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 u.val
  obtain ⟨R, hR⟩ := exists_abstract_form_solution J D hnorm T hb hT
  refine ⟨J.comp R, fun f => ⟨D (R f), (R f).property, fun v d hv => ?_⟩⟩
  let p : V := ⟨WithLp.toLp 2 (v, d), hv⟩
  exact hR f p

theorem graph_form_bound {a : ℝ} {k : Wave} {T : CellL2 →L[ℂ] CellL2}
    {b : ℝ} (hb : 0 < b) (hT : ∀ c, b * ‖c‖ ^ 2 ≤ (inner ℂ c (T c)).re)
    {u f : CellL2} (h : SolvesTransverseForm a k T u f) :
    ∃ c, TransverseCurl a k u c ∧ ‖u‖ ^ 2 + ‖c‖ ^ 2 ≤ (1 + b⁻¹) * ‖f‖ ^ 2 := by
  obtain ⟨c, hc, hform⟩ := h
  have hself : (inner ℂ u u).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  have e := congrArg Complex.re (hform u c hc)
  rw [Complex.add_re, hself] at e
  have he : ‖u‖ ^ 2 + b * ‖c‖ ^ 2 ≤ ‖u‖ * ‖f‖ :=
    (add_le_add (le_refl _) (hT c)).trans
      (e.trans_le ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)))
  have hu : ‖u‖ ≤ ‖f‖ := by
    by_cases h0 : u = 0
    · simp [h0]
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr h0)).mp
    rw [← sq]
    exact (le_add_of_nonneg_right (mul_nonneg hb.le (sq_nonneg _))).trans he
  have hc' : ‖c‖ ^ 2 ≤ b⁻¹ * ‖f‖ ^ 2 := by
    rw [le_inv_mul_iff₀ hb]
    have h₁ := mul_le_mul_of_nonneg_right hu (norm_nonneg f)
    nlinarith [sq_nonneg ‖u‖]
  refine ⟨c, hc, ?_⟩
  rw [add_mul, one_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu 2) hc'

theorem transverse_form_symmetry {a : ℝ} {k : Wave} {T : CellL2 →L[ℂ] CellL2}
    (hT : IsSelfAdjoint T) {R : CellL2 →L[ℂ] CellL2}
    (hR : ∀ f, SolvesTransverseForm a k T (R f) f) : IsSelfAdjoint R := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  obtain ⟨c, hc, e⟩ := hR f
  obtain ⟨d, hd, e'⟩ := hR g
  have he := congrArg star (e (R g) d hd)
  have he' := e' (R f) c hc
  have hs : inner ℂ (T c) d = inner ℂ c (T d) := hT.isSymmetric c d
  rw [star_add] at he
  simp only [← starRingEnd_apply, inner_conj_symm, hs] at he
  exact he'.symm.trans he

/-- Compactness of the transverse Fourier curl graph upgrades strong
coefficient convergence to norm convergence of the cell inverse. -/
theorem tendsto_transverse_form_inverse {a : ℝ} (ha : 0 < a) (k : Wave)
    (T : ℕ → CellL2 →L[ℂ] CellL2) (S : CellL2 →L[ℂ] CellL2)
    (hT : ∀ n, IsSelfAdjoint (T n)) (hS : IsSelfAdjoint S)
    (hconv : ∀ c, Tendsto (fun n => T n c) atTop (𝓝 (S c)))
    {b : ℝ} (hb : 0 < b) (hbT : ∀ n c, b * ‖c‖ ^ 2 ≤ (inner ℂ c (T n c)).re)
    (hbS : ∀ c, b * ‖c‖ ^ 2 ≤ (inner ℂ c (S c)).re)
    (R : ℕ → CellL2 →L[ℂ] CellL2) (Q : CellL2 →L[ℂ] CellL2)
    (hR : ∀ n f, SolvesTransverseForm a k (T n) (R n f) f)
    (hQ : ∀ f, SolvesTransverseForm a k S (Q f) f) : Tendsto R atTop (𝓝 Q) := by
  let r := Real.sqrt (1 + b⁻¹)
  let K := closure {u : CellL2 | ∃ c, TransverseCurl a k u c ∧ ‖u‖ ^ 2 + ‖c‖ ^ 2 ≤ r ^ 2}
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 + b⁻¹ := Real.sq_sqrt (by positivity)
  refine tendsto_of_collectively_compact_selfAdjoint R Q
    (fun n => transverse_form_symmetry (hT n) (hR n)) (transverse_form_symmetry hS hQ)
    ?_ K (compact_closure_transverse_formBall ha k hr) ?_ ?_
  · intro f
    obtain ⟨d, hd, hform⟩ := hQ f
    have hbound (n : ℕ) : ‖R n f - Q f‖ ≤ Real.sqrt b⁻¹ * ‖(S - T n) d‖ := by
      obtain ⟨c, hc, hform_n⟩ := hR n f
      let w := R n f - Q f
      let e := c - d
      have hg : TransverseCurl a k w e := hc.sub hd
      have hc₁ := hform_n w e hg
      have hc₂ := hform w e hg
      have hdiff : inner ℂ w w + inner ℂ e (T n e) = inner ℂ e ((S - T n) d) := by
        have hw : inner ℂ w w = inner ℂ w (R n f) - inner ℂ w (Q f) := inner_sub_right _ _ _
        have he : T n e = T n c - T n d := map_sub (T n) c d
        rw [hw, he, ContinuousLinearMap.sub_apply, inner_sub_right, inner_sub_right]
        linear_combination hc₁ - hc₂
      have hself : (inner ℂ w w).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
      have hsum := congrArg Complex.re hdiff
      rw [Complex.add_re, hself] at hsum
      have hle : ‖w‖ ^ 2 + b * ‖e‖ ^ 2 ≤ ‖e‖ * ‖(S - T n) d‖ :=
        (add_le_add (le_refl _) (hbT n e)).trans
          (hsum.trans_le ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)))
      have he' : ‖e‖ ≤ b⁻¹ * ‖(S - T n) d‖ := by
        rw [le_inv_mul_iff₀ hb]
        by_cases hz : e = 0
        · simp [hz]
        apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
        rw [show b * ‖e‖ * ‖e‖ = b * ‖e‖ ^ 2 by ring, mul_comm _ ‖e‖]
        nlinarith [sq_nonneg ‖w‖]
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hb.le)]
      have hm := mul_le_mul_of_nonneg_right he' (norm_nonneg ((S - T n) d))
      nlinarith [mul_nonneg hb.le (sq_nonneg ‖e‖)]
    apply tendsto_iff_dist_tendsto_zero.2
    have hc : Tendsto (fun _ : ℕ => S d) atTop (𝓝 (S d)) := tendsto_const_nhds
    have ht := (hc.sub (hconv d)).norm.const_mul (Real.sqrt b⁻¹)
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => by simpa only [dist_eq_norm] using hbound n)
    simpa only [ContinuousLinearMap.sub_apply, sub_self, norm_zero, mul_zero] using ht
  · intro n f hf
    obtain ⟨c, hc, he⟩ := graph_form_bound hb (hbT n) (hR n f)
    apply subset_closure
    refine ⟨c, hc, he.trans ?_⟩
    rw [hr2]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf 2)
      (show 0 ≤ 1 + b⁻¹ by positivity)]
  · intro f hf
    obtain ⟨c, hc, he⟩ := graph_form_bound hb hbS (hQ f)
    apply subset_closure
    refine ⟨c, hc, he.trans ?_⟩
    rw [hr2]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf 2)
      (show 0 ≤ 1 + b⁻¹ by positivity)]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Reciprocal coefficient multiplication transported to the cell Fourier coordinates. -/
def conjugateReciprocal (F : CellL2 ≃ₗᵢ[ℂ] Lp Polarization 2 μ)
    (ε : X → ℝ) (hε : AEMeasurable ε μ) {m : ℝ} (hm : 0 < m)
    (hl : ∀ᵐ x ∂μ, m ≤ ε x) : CellL2 →L[ℂ] CellL2 :=
  F.symm.toLinearIsometry.toContinuousLinearMap.comp ((l2ReciprocalMultiplier ε hε hm hl).comp
    F.toLinearIsometry.toContinuousLinearMap)

theorem conjugateReciprocal_inner (F : CellL2 ≃ₗᵢ[ℂ] Lp Polarization 2 μ)
    (ε : X → ℝ) (hε : AEMeasurable ε μ) {m : ℝ} (hm : 0 < m) (hl : ∀ᵐ x ∂μ, m ≤ ε x)
    (u v : CellL2) : inner ℂ u (conjugateReciprocal F ε hε hm hl v) =
      inner ℂ (F u) (l2ReciprocalMultiplier ε hε hm hl (F v)) := by
  rw [← F.inner_map_map u (conjugateReciprocal F ε hε hm hl v)]
  change inner ℂ (F u) (F (F.symm (l2ReciprocalMultiplier ε hε hm hl (F v)))) = _
  rw [F.apply_symm_apply]

theorem conjugateReciprocal_isSelfAdjoint (F : CellL2 ≃ₗᵢ[ℂ] Lp Polarization 2 μ)
    (ε : X → ℝ) (hε : AEMeasurable ε μ) {m : ℝ} (hm : 0 < m) (hl : ∀ᵐ x ∂μ, m ≤ ε x) :
    IsSelfAdjoint (conjugateReciprocal F ε hε hm hl) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change inner ℂ (conjugateReciprocal F ε hε hm hl u) v = _
  rw [← F.inner_map_map (conjugateReciprocal F ε hε hm hl u) v]
  change inner ℂ (F (F.symm (l2ReciprocalMultiplier ε hε hm hl (F u)))) (F v) =
    inner ℂ u (conjugateReciprocal F ε hε hm hl v)
  rw [F.apply_symm_apply, conjugateReciprocal_inner]
  exact l2ReciprocalMultiplier_symmetric ε hε hm hl (F u) (F v)

/-- Uniformly elliptic measurable cell coefficients converging in `L¹` give
norm convergence of the compact transverse curl solution operators at each
fixed quasimomentum. `F` identifies the Fourier amplitudes with the cell `L²`. -/
theorem exists_tendsto_transverse_form_inverse_of_l1 {a : ℝ} (ha : 0 < a) (k : Wave)
    (F : CellL2 ≃ₗᵢ[ℂ] Lp Polarization 2 μ) (ε : ℕ → X → ℝ) (δ : X → ℝ)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hε : ∀ n, AEMeasurable (ε n) μ) (hδ : AEMeasurable δ μ)
    (hlε : ∀ n, ∀ᵐ x ∂μ, m ≤ ε n x) (hlδ : ∀ᵐ x ∂μ, m ≤ δ x)
    (hhε : ∀ n, ∀ᵐ x ∂μ, ε n x ≤ M) (hhδ : ∀ᵐ x ∂μ, δ x ≤ M)
    (hlimit : Tendsto (fun n => eLpNorm (ε n - δ) 1 μ) atTop (𝓝 0)) :
    ∃ (R : ℕ → CellL2 →L[ℂ] CellL2) (Q : CellL2 →L[ℂ] CellL2),
      (∀ n f, SolvesTransverseForm a k (conjugateReciprocal F (ε n) (hε n) hm (hlε n)) (R n f) f) ∧
      (∀ f, SolvesTransverseForm a k (conjugateReciprocal F δ hδ hm hlδ) (Q f) f) ∧
      Tendsto R atTop (𝓝 Q) := by
  let T (n : ℕ) := conjugateReciprocal F (ε n) (hε n) hm (hlε n)
  let S := conjugateReciprocal F δ hδ hm hlδ
  have hT (n : ℕ) (c : CellL2) : M⁻¹ * ‖c‖ ^ 2 ≤ (inner ℂ c (T n c)).re := by
    change M⁻¹ * ‖c‖ ^ 2 ≤ (inner ℂ c (conjugateReciprocal F (ε n) (hε n) hm (hlε n) c)).re
    rw [conjugateReciprocal_inner, ← F.norm_map c]
    exact l2ReciprocalMultiplier_quadratic_lower (ε n) (hε n) hm (hlε n) (hhε n) (F c)
  have hS (c : CellL2) : M⁻¹ * ‖c‖ ^ 2 ≤ (inner ℂ c (S c)).re := by
    change M⁻¹ * ‖c‖ ^ 2 ≤ (inner ℂ c (conjugateReciprocal F δ hδ hm hlδ c)).re
    rw [conjugateReciprocal_inner, ← F.norm_map c]
    exact l2ReciprocalMultiplier_quadratic_lower δ hδ hm hlδ hhδ (F c)
  have hi : 0 < M⁻¹ := inv_pos.mpr hM
  choose R hR using fun n => exists_transverse_form_inverse a k (T n) hi (hT n)
  obtain ⟨Q, hQ⟩ := exists_transverse_form_inverse a k S hi hS
  refine ⟨R, Q, hR, hQ, tendsto_transverse_form_inverse ha k T S
    (fun n => conjugateReciprocal_isSelfAdjoint F (ε n) (hε n) hm (hlε n))
    (conjugateReciprocal_isSelfAdjoint F δ hδ hm hlδ) ?_ hi hT hS R Q hR hQ⟩
  intro c
  exact (F.symm.continuous.tendsto _).comp
    (tendsto_l2ReciprocalMultiplier_of_l1 hm hε hδ hlε hlδ hlimit (F c))

end Fiber

end Maxwell
