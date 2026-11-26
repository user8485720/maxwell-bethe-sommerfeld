import MaxwellND.CellProjection
import Maxwell.CompactResidual
import Maxwell.Coercive

/-! A compact magnetic form inverse gives nearby actual frequency pairs in the
\(n\)-dimensional cell. The shift is adjustable for high-frequency scaling. -/

noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace MaxwellND.Cell
open scoped InnerProductSpace ComplexConjugate
variable {n : ℕ}

/-- Coefficientwise exact magnetic fields. Harmonics at a zero wavevector are
removed, since they carry only zero frequency. -/
def Exact (k : Symbol.Wavevector n) (B : Magnetic n) : Prop :=
  ∀ m, B m ∈ LinearMap.range (exteriorMode (wave k m))

theorem exterior_exact {k : Symbol.Wavevector n} {E : Electric n} {B : Magnetic n}
    (h : Exterior k E B) : Exact k B :=
  fun m => ⟨E m,h m⟩

theorem projectExact_exact (k : Symbol.Wavevector n) (B : Magnetic n) :
    Exact k (projectExact k B) :=
  fun m => (LinearMap.range (exteriorMode (wave k m))).starProjection_apply_mem (B m)

theorem exact_closed {k : Symbol.Wavevector n} {B : Magnetic n} (h : Exact k B) :
    Closed k B := by
  intro m
  obtain ⟨E,he⟩ := h m
  rw [← he]
  exact ⟨(Symbol.dElectric (wave k m) E).property, Symbol.magnetic_d_dElectric (wave k m) E⟩

private theorem exact_smul {k : Symbol.Wavevector n} {B : Magnetic n} (hB : Exact k B) (z : ℂ) :
    Exact k (z • B) := by
  intro m
  exact Submodule.smul_mem _ z (hB m)

private theorem exact_sub {k : Symbol.Wavevector n} {B C : Magnetic n}
    (hB : Exact k B) (hC : Exact k C) : Exact k (B-C) := by
  intro m
  exact Submodule.sub_mem _ (hB m) (hC m)

/-- The shifted reciprocal-material energy form. The factor of two is the
ordered-magnetic-coefficient normalization in the cell Green identity. -/
def SolvesMagneticForm (k : Symbol.Wavevector n) (σ : ℝ)
    (T : Electric n →L[ℂ] Electric n) (u f : Magnetic n) : Prop :=
  ∃ c : Electric n, Exact k u ∧ Codifferential k u c ∧
    ∀ v d, Exact k v → Codifferential k v d →
      (σ : ℂ) * inner ℂ v u + 2 * inner ℂ d (T c) = inner ℂ v f

private theorem projected_inner (k : Symbol.Wavevector n) (m : Lattice n)
    (v w : MagneticMode n) (hw : w ∈ LinearMap.range (exteriorMode (wave k m))) :
    inner ℂ ((LinearMap.range (exteriorMode (wave k m))).starProjection v) w =
      inner ℂ v w := by
  have h := (LinearMap.range (exteriorMode (wave k m))).starProjection_inner_eq_zero v w hw
  rw [inner_sub_left, sub_eq_zero] at h
  exact h.symm

/-- A variational solution with an exact source satisfies the full exterior
graph, by testing each Fourier coefficient against the projected single mode. -/
theorem exterior_of_magneticForm {k : Symbol.Wavevector n} {σ : ℝ}
    {T : Electric n →L[ℂ] Electric n} {u f : Magnetic n} {c : Electric n}
    (hu : Exact k u) (hf : Exact k f)
    (hform : ∀ v d, Exact k v → Codifferential k v d →
      (σ : ℂ) * inner ℂ v u + 2 * inner ℂ d (T c) = inner ℂ v f) :
    Exterior k (T c) (f - (σ : ℂ) • u) := by
  intro m
  apply ext_inner_left ℂ
  intro w
  let S := LinearMap.range (exteriorMode (wave k m))
  let w' := S.starProjection w
  have hw' : w' ∈ S := S.starProjection_apply_mem w
  let v : Magnetic n := lp.single 2 m w'
  let d : Electric n := lp.single 2 m (codifferentialMode (wave k m) w')
  have hv : Exact k v := by
    intro j
    by_cases hj : j = m
    · subst j
      simpa [v] using hw'
    · change v j ∈ LinearMap.range (exteriorMode (wave k j))
      simp only [v, lp.single_apply, Pi.single_eq_of_ne hj]
      exact Submodule.zero_mem _
  have hd : Codifferential k v d := by
    intro j
    by_cases hj : j = m
    · subst j
      simp [v,d]
    · change codifferentialMode (wave k j) (v j) = d j
      simp [v,d,lp.single_apply,Pi.single_eq_of_ne hj]
  have htest := hform v d hv hd
  simp only [v,d,lp.inner_single_left] at htest
  have ha := ((exact_closed hv) m).choose
  have ha' : Alternating w' := by simpa [v] using ha
  have hg := mode_green (wave k m) w' ((T c) m) ha'
  have he : inner ℂ w' (exteriorMode (wave k m) ((T c) m)) =
      inner ℂ w' (f m - (σ : ℂ) • u m) := by
    rw [hg, inner_sub_right, inner_smul_right]
    exact eq_sub_of_add_eq' htest
  change inner ℂ w (exteriorMode (wave k m) ((T c) m)) =
    inner ℂ w (f m - (σ : ℂ) • u m)
  have htarget : f m - (σ : ℂ) • u m ∈ S :=
    Submodule.sub_mem S (hf m) (Submodule.smul_mem S _ (hu m))
  rwa [projected_inner k m w _ ⟨(T c) m,rfl⟩, projected_inner k m w _ htarget] at he

/-- A nonzero eigenvalue of the compact magnetic form inverse gives an actual
pair at energy \(s^{-1}-\sigma\). -/
theorem pair_of_magneticForm_eigen {k : Symbol.Wavevector n} {σ : ℝ}
    {A T : Electric n →L[ℂ] Electric n} {R : Magnetic n →L[ℂ] Magnetic n}
    (hAT : ∀ x, A (T x) = x) (hR : ∀ f, SolvesMagneticForm k σ T (R f) f)
    {s : ℝ} (hs : s ≠ 0) {v : Magnetic n} (hv : v ≠ 0) (he : R v = (s : ℂ) • v) :
    ∃ B E, B ≠ 0 ∧ Pair k A (s⁻¹-σ) B E := by
  obtain ⟨c,hc,hδ,hform⟩ := hR v
  have hsC : (s:ℂ) ≠ 0 := by exact_mod_cast hs
  have hmem : Exact k v := by
    rw [he] at hc
    simpa only [inv_smul_smul₀ hsC] using exact_smul hc ((s:ℂ)⁻¹)
  have hd := exterior_of_magneticForm hc hmem hform
  have hid : (((s⁻¹-σ : ℝ) : ℂ)) • R v = v-(σ : ℂ) • R v := by
    rw [he, Complex.ofReal_sub, Complex.ofReal_inv, sub_smul, inv_smul_smul₀ hsC]
  rw [← hid] at hd
  refine ⟨R v,T c,?_,?_,hd⟩
  · rw [he]
    exact smul_ne_zero hsC hv
  · rw [hAT]
    exact hδ
/-- A strict relative residual for the shifted inverse yields an exact positive
frequency. The inverse spectral tolerance is scaled by the shift before
converting from squared energy to frequency. -/
theorem exists_frequency_near_shifted_residual {σ : ℝ} (hσ : 0 < σ) {k : Symbol.Wavevector n}
    {A T : Electric n →L[ℂ] Electric n} {R : Magnetic n →L[ℂ] Magnetic n}
    (hAT : ∀ x, A (T x) = x) (hR : ∀ f, SolvesMagneticForm k σ T (R f) f)
    (hcomp : IsCompactOperator R) (hsa : IsSelfAdjoint R)
    (x : Magnetic n) {ω ε : ℝ} (hω : 0 < ω) (hε : 0 < ε) (hsmall : ε < 1/2)
    (henergy : 2 * (σ+ω^2) * ε < ω^2)
    (hres : ‖x - ((σ+ω^2 : ℝ) : ℂ) • R x‖ < ε * ‖x‖) :
    ∃ ν : ℝ, 0 < ν ∧ |ν-ω| ≤ 2 * (σ+ω^2) * ε / ω ∧
      ∃ B E, B ≠ 0 ∧ Pair k A (ν^2) B E := by
  let m : ℝ := σ + ω^2
  let r := m⁻¹
  let δ := r * ε
  have hm : 0 < m := by dsimp [m]; positivity
  have hr : 0 < r := inv_pos.mpr hm
  have hδ : 0 < δ := mul_pos hr hε
  have hδr : δ < r := by
    simpa only [δ, mul_one] using mul_lt_mul_of_pos_left
      (hsmall.trans (by norm_num : (1/2 : ℝ) < 1)) hr
  have hrm : r * m = 1 := inv_mul_cancel₀ hm.ne'
  have hrmC : (r : ℂ) * (m : ℂ) = 1 := by exact_mod_cast hrm
  have hidentity : R x - (r : ℂ) • x = -((r : ℂ) • (x - (m : ℂ) • R x)) := by
    rw [smul_sub, smul_smul, hrmC, one_smul]
    abel
  have hres' : ‖R x - (r : ℂ) • x‖ < δ * ‖x‖ := by
    rw [hidentity, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    change ‖x - (m : ℂ) • R x‖ < ε * ‖x‖ at hres
    simpa only [δ, mul_assoc] using mul_lt_mul_of_pos_left hres hr
  obtain ⟨s, hsabs, v, hv, he⟩ :=
    Maxwell.exists_eigenvalue_near_of_compact_selfAdjoint_residual R hcomp hsa x hδ hδr hres'
  have hhalfs : r/2 < s := by
    have hh := (abs_lt.mp hsabs).1
    have hh' := mul_lt_mul_of_pos_left hsmall hr
    dsimp only [δ] at hh
    linarith
  have hs : 0 < s := (half_pos hr).trans hhalfs
  have hri : r⁻¹ = m := inv_inv _
  have hdiff : |s⁻¹-σ-ω^2| < 2*m*ε := by
    have heq : s⁻¹ - σ - ω^2 = (r-s) / (s*r) := by
      calc
        _ = s⁻¹ - r⁻¹ := by rw [hri]; dsimp [m]; ring
        _ = _ := by field_simp [hs.ne', hr.ne']
    rw [heq, abs_div, abs_sub_comm, abs_of_pos (mul_pos hs hr)]
    calc
      |s-r| / (s*r) < δ / (s*r) := (div_lt_div_iff_of_pos_right (mul_pos hs hr)).mpr hsabs
      _ = ε / s := by dsimp only [δ]; field_simp [hs.ne', hr.ne']
      _ ≤ ε / (r/2) := div_le_div_of_nonneg_left hε.le (half_pos hr) hhalfs.le
      _ = 2*m*ε := by rw [show ε / (r/2) = 2 * r⁻¹ * ε by
        field_simp [hr.ne'], hri]
  let E := s⁻¹ - σ
  have hE : 0 < E := by
    have hlow := (abs_lt.mp hdiff).1
    change 2*m*ε < ω^2 at henergy
    dsimp only [E]
    linarith
  let ν := Real.sqrt E
  have hν : 0 < ν := Real.sqrt_pos.mpr hE
  have hνsq : ν^2 = E := Real.sq_sqrt hE.le
  have hfactor : |ν-ω| * (ν+ω) = |ν^2-ω^2| := by
    rw [← abs_of_pos (add_pos hν hω), ← abs_mul]
    congr 1
    ring
  have hfreq : |ν-ω| ≤ 2*m*ε/ω := by
    apply (le_div_iff₀ hω).mpr
    calc
      |ν-ω| * ω ≤ |ν-ω| * (ν+ω) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hν.le) (abs_nonneg _)
      _ = |ν^2-ω^2| := hfactor
      _ ≤ 2*m*ε := by rw [hνsq]; exact hdiff.le
  refine ⟨ν, hν, hfreq, ?_⟩
  rw [hνsq]
  exact pair_of_magneticForm_eigen hAT hR hs.ne' hv he


private abbrev GraphAmbient (n : ℕ) := WithLp 2 (Magnetic n × Electric n)

private def formGraph (k : Symbol.Wavevector n) : Submodule ℂ (GraphAmbient n) where
  carrier := {p | Exact k p.fst ∧ Codifferential k p.fst p.snd}
  zero_mem' := ⟨fun m => Submodule.zero_mem _, fun m => (codifferentialMode (wave k m)).map_zero⟩
  add_mem' := by
    rintro p q ⟨hp,hpδ⟩ ⟨hq,hqδ⟩
    refine ⟨fun m => Submodule.add_mem _ (hp m) (hq m), ?_⟩
    intro m
    change codifferentialMode (wave k m) (p.fst m + q.fst m) = p.snd m + q.snd m
    rw [map_add, hpδ m, hqδ m]
  smul_mem' := by
    rintro z p ⟨hp,hpδ⟩
    refine ⟨exact_smul hp z, ?_⟩
    intro m
    change codifferentialMode (wave k m) (z • p.fst m) = z • p.snd m
    rw [map_smul, hpδ m]

private def modeL {ι H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (m : ι) :
    lp (fun _ : ι => H) 2 →L[ℂ] H :=
  ({toFun := fun u => u m, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl} :
    lp (fun _ : ι => H) 2 →ₗ[ℂ] H).mkContinuous 1
      (fun u => by simpa using lp.norm_apply_le_norm (by norm_num) u m)

private theorem isClosed_formGraph (k : Symbol.Wavevector n) :
    IsClosed (formGraph k : Set (GraphAmbient n)) := by
  let B (m : Lattice n) : GraphAmbient n →L[ℂ] MagneticMode n :=
    (modeL m).comp (WithLp.fstL 2 ℂ _ _)
  let D (m : Lattice n) : GraphAmbient n →L[ℂ] ElectricMode n :=
    (modeL m).comp (WithLp.sndL 2 ℂ _ _)
  change IsClosed {p : GraphAmbient n | (∀ m, B m p ∈ LinearMap.range
      (exteriorMode (wave k m))) ∧
      ∀ m, (codifferentialMode (wave k m)).toContinuousLinearMap (B m p) = D m p}
  simp only [Set.setOf_and, Set.setOf_forall]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro m
    simp_rw [← (LinearMap.range (exteriorMode (wave k m))).starProjection_eq_self_iff]
    exact isClosed_eq
      ((LinearMap.range (exteriorMode (wave k m))).starProjection.continuous.comp
        (B m).continuous) (B m).continuous
  · exact isClosed_iInter fun m => isClosed_eq
      ((codifferentialMode (wave k m)).toContinuousLinearMap.continuous.comp (B m).continuous)
      (D m).continuous

private abbrev FormSpace (k : Symbol.Wavevector n) := ↥(formGraph k)

private instance (k : Symbol.Wavevector n) : CompleteSpace (FormSpace k) :=
  (isClosed_formGraph k).completeSpace_coe

private theorem exists_shifted_form_solution {V H E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : V →L[ℂ] H) (D : V →L[ℂ] E)
    (hn : ∀ v : V, ‖v‖^2 = ‖J v‖^2 + ‖D v‖^2)
    (σ : ℝ) (hσ : 0 < σ) (T : E →L[ℂ] E) {b : ℝ} (hb : 0 < b)
    (hT : ∀ c, b * ‖c‖^2 ≤ (inner ℂ c (T c)).re) :
    ∃ R : H →L[ℂ] V, ∀ f v,
      (σ : ℂ) * inner ℂ (J v) (J (R f)) + 2 * inner ℂ (D v) (T (D (R f))) =
      inner ℂ (J v) f := by
  let S : V →L[ℂ] V := (σ : ℂ) • (J.adjoint.comp J) + (2 : ℂ) • (D.adjoint.comp (T.comp D))
  have hs (v u : V) : inner ℂ v (S u) =
      (σ : ℂ) * inner ℂ (J v) (J u) + 2 * inner ℂ (D v) (T (D u)) := by
    simp only [S, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, inner_add_right, inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right]
  have hcoer (u : V) : min σ (2*b) * ‖u‖^2 ≤ (inner ℂ u (S u)).re := by
    have hself : (inner ℂ (J u) (J u)).re = ‖J u‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hs, Complex.add_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, hself, hn, mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) ?_
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (by linarith [hT (D u)])
  have hm : 0 < min σ (2*b) := lt_min hσ (by positivity)
  have hker : S.ker = ⊥ := LinearMap.ker_eq_bot'.2 fun u hu => by
    by_contra hn'
    have e := hcoer u
    change S u = 0 at hu
    rw [hu, inner_zero_right, Complex.zero_re] at e
    exact (not_lt_of_ge e) (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hn')))
  have hsurj : S.range = ⊤ :=
    LinearMap.range_eq_top.2 (Maxwell.surjective_of_re_inner_coercive S hm hcoer)
  let B := (ContinuousLinearEquiv.ofBijective S hker hsurj).symm
  refine ⟨B.toContinuousLinearMap.comp J.adjoint, fun f v => ?_⟩
  let u := B (J.adjoint f)
  have hu : S u = J.adjoint f := ContinuousLinearEquiv.ofBijective_apply_symm_apply _ _ _ _
  have he := hs v u
  rw [hu, J.adjoint_inner_right v f] at he
  exact he.symm

/-- The coercive shifted form defines an everywhere-defined bounded inverse on
the magnetic Fourier space, with its output in the exact graph. -/
theorem exists_magneticForm_inverse (k : Symbol.Wavevector n) (σ : ℝ) (hσ : 0 < σ)
    (T : Electric n →L[ℂ] Electric n) {b : ℝ} (hb : 0 < b)
    (hT : ∀ c, b * ‖c‖^2 ≤ (inner ℂ c (T c)).re) :
    ∃ R : Magnetic n →L[ℂ] Magnetic n, ∀ f, SolvesMagneticForm k σ T (R f) f := by
  let V := FormSpace k
  let J : V →L[ℂ] Magnetic n := (WithLp.fstL 2 ℂ _ _).comp (formGraph k).subtypeL
  let D : V →L[ℂ] Electric n := (WithLp.sndL 2 ℂ _ _).comp (formGraph k).subtypeL
  have hn (u : V) : ‖u‖^2 = ‖J u‖^2 + ‖D u‖^2 := WithLp.prod_norm_sq_eq_of_L2 u.val
  obtain ⟨R,hR⟩ := exists_shifted_form_solution J D hn σ hσ T hb hT
  refine ⟨J.comp R, fun f => ⟨D (R f), (R f).property.1, (R f).property.2, ?_⟩⟩
  intro v d hv hd
  let w : V := ⟨WithLp.toLp 2 (v,d), hv, hd⟩
  exact hR f w

private theorem formInverse_symmetry {k : Symbol.Wavevector n} {σ : ℝ}
    {T : Electric n →L[ℂ] Electric n} (hT : IsSelfAdjoint T)
    {R : Magnetic n →L[ℂ] Magnetic n} (hR : ∀ f, SolvesMagneticForm k σ T (R f) f) :
    IsSelfAdjoint R := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  obtain ⟨c,hc,hδ,ef⟩ := hR f
  obtain ⟨d,hd,hdδ,eg⟩ := hR g
  have hconj := congrArg (fun z : ℂ => conj z) (ef (R g) d hd hdδ)
  have hsym := hT.isSymmetric c d
  change inner ℂ (T c) d = inner ℂ c (T d) at hsym
  simp only [map_add, map_mul, Complex.conj_ofReal, map_ofNat, inner_conj_symm, hsym]
    at hconj
  exact (eg (R f) c hc hδ).symm.trans hconj

private theorem formInverse_bounds {k : Symbol.Wavevector n} {σ b : ℝ} (hσ : 0 < σ)
    (hb : 0 < b) {T : Electric n →L[ℂ] Electric n}
    (hT : ∀ c, b * ‖c‖^2 ≤ (inner ℂ c (T c)).re) {u f : Magnetic n}
    (h : SolvesMagneticForm k σ T u f) (hf : ‖f‖ ≤ 1) :
    ∃ c, Exact k u ∧ Codifferential k u c ∧ ‖u‖ ≤ σ⁻¹ ∧ ‖c‖ ≤ 1 + σ⁻¹ / (2*b) := by
  obtain ⟨c,hc,hδ,e⟩ := h
  have hreal := congrArg Complex.re (e u c hc hδ)
  have hself : (inner ℂ u u).re = ‖u‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    hself] at hreal
  have henergy : σ * ‖u‖^2 + 2*b * ‖c‖^2 ≤ ‖u‖ := by
    calc
      _ ≤ σ * ‖u‖^2 + 2 * (inner ℂ c (T c)).re := by linarith [hT c]
      _ = (inner ℂ u f).re := hreal
      _ ≤ ‖inner ℂ u f‖ := Complex.re_le_norm _
      _ ≤ ‖u‖ * ‖f‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hf (norm_nonneg u)
  have hu : ‖u‖ ≤ σ⁻¹ := by
    by_cases hz : u = 0
    · simp [hz,hσ.le]
    have hh : σ * ‖u‖^2 ≤ ‖u‖ := by nlinarith [sq_nonneg ‖c‖]
    have hp := (norm_pos_iff.mpr hz)
    have hs : σ * ‖u‖ ≤ 1 := by
      apply (mul_le_mul_iff_right₀ hp).mp
      nlinarith only [hh]
    have ht : ‖u‖ ≤ 1 / σ := (le_div_iff₀ hσ).2 (by simpa only [mul_comm] using hs)
    simpa only [one_div] using ht
  have hcs : ‖c‖^2 ≤ σ⁻¹ / (2*b) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*b)).2
    nlinarith [sq_nonneg ‖u‖]
  refine ⟨c,hc,hδ,hu,?_⟩
  nlinarith [sq_nonneg (‖c‖ - 1/2)]

/-- The actual periodic inverse of the coercive magnetic form is compact and
self-adjoint. This applies to a bounded measurable reciprocal coefficient. -/
theorem exists_compact_periodic_form_inverse (σ : ℝ) (hσ : 0 < σ)
    (T : Electric n →L[ℂ] Electric n) (hsym : IsSelfAdjoint T) {b : ℝ} (hb : 0 < b)
    (hT : ∀ c, b * ‖c‖^2 ≤ (inner ℂ c (T c)).re) :
    ∃ R : Magnetic n →L[ℂ] Magnetic n, IsCompactOperator R ∧ IsSelfAdjoint R ∧
      ∀ f, SolvesMagneticForm 0 σ T (R f) f := by
  obtain ⟨R,hR⟩ := exists_magneticForm_inverse 0 σ hσ T hb hT
  refine ⟨R,?_,formInverse_symmetry hsym hR,hR⟩
  apply (isCompactOperator_iff_image_closedBall_subset_compact R.toLinearMap zero_lt_one).2
  let M := max σ⁻¹ (1 + σ⁻¹ / (2*b))
  have hM : 0 ≤ M := (inv_nonneg.mpr hσ.le).trans (le_max_left _ _)
  refine ⟨_,compact_closure_magnetic_graphBall (n := n) 0 M hM,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  have hf' : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hf
  obtain ⟨c,hc,hδ,hu,hc'⟩ := formInverse_bounds hσ hb hT (hR f) hf'
  apply subset_closure
  exact ⟨hu.trans (le_max_left _ _),0,c,by simp, exact_closed hc,hδ,hc'.trans (le_max_right _ _)⟩


private theorem inner_projectExact_right {k : Symbol.Wavevector n} {V : Magnetic n}
    (hV : Exact k V) (B : Magnetic n) :
    inner ℂ V (projectExact k B) = inner ℂ V B := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro m
  have h := congrArg (fun w : ℂ => conj w) (projected_inner k m (B m) (V m) (hV m))
  simpa only [inner_conj_symm] using h

private theorem codifferential_sub' {k : Symbol.Wavevector n} {B C : Magnetic n}
    {D E : Electric n} (h : Codifferential k B D) (h' : Codifferential k C E) :
    Codifferential k (B-C) (D-E) := by
  intro m
  change codifferentialMode (wave k m) (B m - C m) = D m - E m
  rw [map_sub,h m,h' m]

/-- At shift \(\omega^2\) the inverse defect of a normalized first-order pair
loses a factor \(1/\omega\), compensating the inverse-to-frequency conversion. -/
theorem shifted_residual_of_pair {k : Symbol.Wavevector n}
    {A T : Electric n →L[ℂ] Electric n} {R : Magnetic n →L[ℂ] Magnetic n}
    (hTA : ∀ x, T (A x) = x) {b ω : ℝ} (hb : 0 < b) (hω : 0 < ω)
    (hT : ∀ c, b * ‖c‖^2 ≤ (inner ℂ c (T c)).re)
    (hR : ∀ f, SolvesMagneticForm k (ω^2) T (R f) f)
    {B F : Magnetic n} {E D : Electric n}
    (hAlt : ∀ m, Alternating (B m)) (hF : Exterior k E F) (hD : Codifferential k B D) :
    let p := projectExact k B
    ‖p - (((ω^2+ω^2 : ℝ) : ℂ)) • R p‖ ≤
      (‖F-(ω:ℂ) • B‖ + 2*‖T‖*‖D-(ω:ℂ) • A E‖) / (min 1 (2*b) * ω) := by
  dsimp only
  let p := projectExact k B
  let q := (((ω^2+ω^2 : ℝ) : ℂ)) • p
  let u := R q
  let w := p-u
  let f := F-(ω:ℂ) • B
  let g := D-(ω:ℂ) • A E
  obtain ⟨c,hU,hUδ,hform⟩ := hR q
  let d := D-c
  have hW := exact_sub (projectExact_exact k B) hU
  have hWδ : Codifferential k w d :=
    codifferential_sub' (projectExact_codifferential hAlt hD) hUδ
  have hproj : inner ℂ w p = inner ℂ w B := inner_projectExact_right hW B
  have htest := hform w d hW hWδ
  change ((ω^2 : ℝ) : ℂ) * inner ℂ w u + 2 * inner ℂ d (T c) = inner ℂ w q at htest
  rw [show inner ℂ w q = (((ω^2+ω^2 : ℝ) : ℂ)) * inner ℂ w p from inner_smul_right _ _ _] at htest
  have hgreen := green (fun m => ((exact_closed hW) m).choose) hF hWδ
  change inner ℂ w F = 2 * inner ℂ d E at hgreen
  have hTD : T D = (ω:ℂ) • E + T g := by
    rw [show T g = T D-(ω:ℂ) • E by
      change T (D - (ω : ℂ) • A E) = T D - (ω : ℂ) • E
      rw [map_sub,map_smul,hTA]]
    abel
  have hcomplex : ((ω^2 : ℝ) : ℂ) * inner ℂ w w + 2 * inner ℂ d (T d) =
      (ω:ℂ) * inner ℂ w f + 2 * inner ℂ d (T g) := by
    rw [show inner ℂ w w = inner ℂ w p - inner ℂ w u from inner_sub_right _ _ _,
      show T d = T D - T c from map_sub T _ _, inner_sub_right, hTD, inner_add_right,
      inner_smul_right, show inner ℂ w f = inner ℂ w F - (ω:ℂ) * inner ℂ w B by
        change inner ℂ w (F - (ω : ℂ) • B) = _
        rw [inner_sub_right,inner_smul_right],
      ← hproj]
    push_cast at htest ⊢
    linear_combination -htest - (ω:ℂ) * hgreen
  have hreal := congrArg Complex.re hcomplex
  have hwself : (inner ℂ w w).re = ‖w‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    hwself] at hreal
  have hfg : ω^2 * ‖w‖^2 + 2*b*‖d‖^2 ≤
      ω * ‖w‖ * ‖f‖ + 2 * ‖d‖ * ‖T‖ * ‖g‖ := by
    have hfinner : (inner ℂ w f).re ≤ ‖w‖ * ‖f‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hginner : (inner ℂ d (T g)).re ≤ ‖d‖ * (‖T‖ * ‖g‖) :=
      (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (T.le_opNorm g) (norm_nonneg _)))
    nlinarith [mul_le_mul_of_nonneg_left hfinner hω.le, hT d]
  let β := min 1 (2*b)
  let Q := max (ω * ‖w‖) ‖d‖
  let C := ‖f‖+2*‖T‖*‖g‖
  have hβ : 0 < β := lt_min zero_lt_one (by positivity)
  have hQw : ω * ‖w‖ ≤ Q := le_max_left _ _
  have hQd : ‖d‖ ≤ Q := le_max_right _ _
  have hQn : 0 ≤ Q := (norm_nonneg d).trans hQd
  have hleft : β * Q^2 ≤ ω^2 * ‖w‖^2 + 2*b*‖d‖^2 := by
    rcases le_total (ω * ‖w‖) ‖d‖ with hle | hge
    · rw [show Q = ‖d‖ from max_eq_right hle]
      exact (mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (2*b)) (sq_nonneg _)).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [show Q = ω*‖w‖ from max_eq_left hge, mul_pow]
      have hmono : β * (ω^2*‖w‖^2) ≤ ω^2*‖w‖^2 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (min_le_left (1:ℝ) (2*b)) (show 0 ≤ ω^2*‖w‖^2 by positivity)
      exact hmono.trans (le_add_of_nonneg_right (by positivity))

  have hright : ω * ‖w‖ * ‖f‖ + 2 * ‖d‖ * ‖T‖ * ‖g‖ ≤ Q * C := by
    have hf' := mul_le_mul_of_nonneg_right hQw (norm_nonneg f)
    have hg' := mul_le_mul_of_nonneg_right hQd
      (show 0 ≤ 2*‖T‖*‖g‖ by positivity)
    dsimp [C]
    nlinarith only [hf',hg']
  have hscale : β * Q ≤ C := by
    by_cases hz : Q = 0
    · simp only [hz,mul_zero]
      dsimp [C]
      positivity
    have hpos : 0 < Q := lt_of_le_of_ne hQn (Ne.symm hz)
    apply (mul_le_mul_iff_right₀ hpos).mp
    have hbnd := hleft.trans (hfg.trans hright)
    nlinarith only [hbnd]
  have hfinal : ‖w‖ ≤ C / (β*ω) := by
    apply (le_div_iff₀ (mul_pos hβ hω)).2
    have h := mul_le_mul_of_nonneg_left hQw hβ.le
    nlinarith only [h,hscale]
  change ‖p - (((ω^2+ω^2 : ℝ) : ℂ)) • R p‖ ≤ C / (β*ω)
  simpa only [w,u,q,map_smul] using hfinal

/-- A sufficiently accurate periodic first-order quasimode lies near an
actual positive periodic Maxwell frequency, with no frequency-dependent
loss in the first-order defect. -/
theorem exists_periodic_frequency_near_pair
    {A T : Electric n →L[ℂ] Electric n} (hAT : ∀ x, A (T x) = x) (hTA : ∀ x, T (A x) = x)
    (hsa : IsSelfAdjoint T) {b ω ε : ℝ} (hb : 0 < b) (hω : 0 < ω)
    (hT : ∀ c, b * ‖c‖^2 ≤ (inner ℂ c (T c)).re) (hε : 0 < ε) (hs : ε < 1/4)
    {B F : Magnetic n} {E D : Electric n} (hAlt : ∀ m, Alternating (B m))
    (hF : Exterior 0 E F) (hD : Codifferential 0 B D)
    (hres : ‖F-(ω:ℂ) • B‖ + 2*‖T‖*‖D-(ω:ℂ) • A E‖ <
      ε * (min 1 (2*b) * ω) * (‖B‖ - ‖F-(ω:ℂ) • B‖/ω)) :
    ∃ ν : ℝ, 0 < ν ∧ |ν-ω| ≤ 4*ω*ε ∧ ∃ B' E', B' ≠ 0 ∧ Pair 0 A (ν^2) B' E' := by
  obtain ⟨R,hc,hsa',hR⟩ := exists_compact_periodic_form_inverse (ω^2) (sq_pos_of_pos hω) T hsa hb hT
  let p := projectExact 0 B
  let ρ := ‖F-(ω:ℂ) • B‖
  let β := min 1 (2*b)
  have hβ : 0 < β := lt_min zero_lt_one (by positivity)
  have hdist := projectExact_residual hF B (ω:ℂ)
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hω.le] at hdist
  have hdist' : ‖B-p‖ ≤ ρ/ω := (le_div_iff₀ hω).2 (by simpa [p,ρ,mul_comm] using hdist)
  have hB : ‖B‖ ≤ ‖p‖ + ‖B-p‖ := by
    simpa only [add_sub_cancel] using norm_add_le p (B-p)
  have hp : ‖B‖ - ρ/ω ≤ ‖p‖ := by linarith
  have herr := shifted_residual_of_pair hTA hb hω hT hR hAlt hF hD
  have ht : ‖p - (((ω^2+ω^2 : ℝ) : ℂ)) • R p‖ < ε * ‖p‖ := by
    apply herr.trans_lt
    apply (div_lt_iff₀ (mul_pos hβ hω)).2
    have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ ε * (β*ω) by positivity)
    have heq : ε * (β*ω) * ‖p‖ = (ε*‖p‖)*(β*ω) := by ring
    rw [heq] at h
    exact hres.trans_le h
  have hsmall : ε < 1/2 := by linarith
  have henergy : 2 * (ω^2+ω^2) * ε < ω^2 := by
    have h := mul_lt_mul_of_pos_right hs (sq_pos_of_pos hω)
    nlinarith only [h]
  obtain ⟨ν,hν,hνdist,B',E',hB',hpair⟩ := exists_frequency_near_shifted_residual
    (sq_pos_of_pos hω) hAT hR hc hsa' p hω hε hsmall henergy ht
  refine ⟨ν,hν,?_,B',E',hB',hpair⟩
  calc
    |ν-ω| ≤ 2*(ω^2+ω^2)*ε/ω := hνdist
    _ = 4*ω*ε := by
      field_simp [hω.ne']
      ring


section Scalar
open MeasureTheory
local instance periodicComparisonCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private theorem scalarMaterial_inv_cancel {a : Torus n → ℝ}
    (ha : AEMeasurable a volume) {M L : ℝ}
    (hA : ∀ᵐ x ∂volume, |a x| ≤ M) (hI : ∀ᵐ x ∂volume, |(a x)⁻¹| ≤ L)
    (hne : ∀ᵐ x ∂volume, a x ≠ 0) (u : Electric n) :
    scalarMaterial a ha hA (scalarMaterial (fun x => (a x)⁻¹) ha.inv hI u) = u ∧
      scalarMaterial (fun x => (a x)⁻¹) ha.inv hI (scalarMaterial a ha hA u) = u := by
  let F := cellFourier n (Fin n)
  let A := scalarMaterial a ha hA
  let T := scalarMaterial (fun x => (a x)⁻¹) ha.inv hI
  constructor
  · apply F.injective
    apply Lp.ext
    filter_upwards [scalarMaterial_ae a ha hA (T u),
      scalarMaterial_ae (fun x => (a x)⁻¹) ha.inv hI u, hne] with x h₁ h₂ hx
    change F (A (T u)) x = F u x
    rw [h₁,h₂,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hx,Complex.ofReal_one,one_smul]
  · apply F.injective
    apply Lp.ext
    filter_upwards [scalarMaterial_ae (fun x => (a x)⁻¹) ha.inv hI (A u),
      scalarMaterial_ae a ha hA u, hne] with x h₁ h₂ hx
    change F (T (A u)) x = F u x
    rw [h₁,h₂,smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hx,Complex.ofReal_one,one_smul]

/-- Periodic comparison for the actual bounded measurable dielectric. The
constants use only pointwise ellipticity and the first-order residual. -/
theorem exists_periodic_frequency_near_scalar_pair {a : Torus n → ℝ}
    (ha : AEMeasurable a volume) {m M ω ε : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hA : ∀ᵐ x ∂volume, |a x| ≤ M) (hlo : ∀ᵐ x ∂volume, m ≤ a x)
    (hω : 0 < ω) (hε : 0 < ε) (hs : ε < 1/4)
    {B F : Magnetic n} {E D : Electric n} (hAlt : ∀ j, Alternating (B j))
    (hF : Exterior 0 E F) (hD : Codifferential 0 B D)
    (hres : ‖F-(ω:ℂ) • B‖ + 2*m⁻¹*‖D-(ω:ℂ) • scalarMaterial a ha hA E‖ <
      ε * (min 1 (2*M⁻¹) * ω) * (‖B‖ - ‖F-(ω:ℂ) • B‖/ω)) :
    ∃ ν : ℝ, 0 < ν ∧ |ν-ω| ≤ 4*ω*ε ∧
      ∃ B' E', B' ≠ 0 ∧ Pair 0 (scalarMaterial a ha hA) (ν^2) B' E' := by
  have hI : ∀ᵐ x ∂volume, |(a x)⁻¹| ≤ m⁻¹ := by
    filter_upwards [hlo] with x hx
    have hax := hm.trans_le hx
    rw [abs_of_pos (inv_pos.mpr hax)]
    exact (inv_le_inv₀ hax hm).2 hx
  have hb : ∀ᵐ x ∂volume, M⁻¹ ≤ (a x)⁻¹ := by
    filter_upwards [hlo,hA] with x h₁ h₂
    exact (inv_le_inv₀ hM (hm.trans_le h₁)).2 ((le_abs_self _).trans h₂)
  have hn : ∀ᵐ x ∂volume, a x ≠ 0 := hlo.mono fun x hx => (hm.trans_le hx).ne'
  let T := scalarMaterial (fun x => (a x)⁻¹) ha.inv hI
  have hsym : IsSelfAdjoint T :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (scalarMaterial_symmetric _ ha.inv hI)
  have hT := norm_scalarMaterial_le (fun x => (a x)⁻¹) ha.inv hI (inv_nonneg.mpr hm.le)
  refine exists_periodic_frequency_near_pair
    (fun u => (scalarMaterial_inv_cancel ha hA hI hn u).1)
    (fun u => (scalarMaterial_inv_cancel ha hA hI hn u).2) hsym
      (inv_pos.mpr hM) hω (scalarMaterial_coercive _ ha.inv hI hb) hε hs hAlt hF hD ?_
  apply lt_of_le_of_lt ?_ hres
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hT (show (0:ℝ) ≤ 2 by norm_num))
    (norm_nonneg (D - (ω:ℂ) • scalarMaterial a ha hA E)))

end Scalar
end MaxwellND.Cell
