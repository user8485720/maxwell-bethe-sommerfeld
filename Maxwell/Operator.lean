import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Tactic

/-!
# Whole-space magnetic Maxwell operator

The medium lives on `ℝ³` with Lebesgue measure. The field is the Hilbert sum of
three complex `L²` spaces. Schwartz tests encode the distributional derivatives.
The operator is specified by its graph, so the unbounded operator is never
applied to a vector outside its domain.
-/

noncomputable section
namespace Maxwell

open MeasureTheory
open scoped SchwartzMap

abbrev Space := Fin 3 → ℝ
abbrev ScalarL2 := Lp ℂ 2 (volume : Measure Space)
abbrev Field := PiLp 2 (fun _ : Fin 3 => ScalarL2)
abbrev Test := SchwartzMap Space ℂ

/-- The classical directional derivative of a scalar test in a coordinate direction. -/
def partialTest (i : Fin 3) (φ : Test) : Test :=
  SchwartzMap.evalCLM ℝ Space ℂ (Pi.single i 1) (SchwartzMap.fderivCLM ℝ Space ℂ φ)

/-- The gradient of a Schwartz test as a vector of three complex `L²` classes. -/
def testGradient (φ : Test) : Field :=
  WithLp.toLp 2 (fun i => (partialTest i φ).toLp 2 volume)

/-- The closed complex subspace on which the distributional divergence vanishes. -/
def solenoidalSpace : Submodule ℂ Field :=
  (Submodule.span ℂ (Set.range testGradient))ᗮ

abbrev Solenoidal := ↥solenoidalSpace

instance : CompleteSpace Solenoidal := by unfold Solenoidal solenoidalSpace; infer_instance

theorem mem_solenoidalSpace_iff (u : Field) :
    u ∈ solenoidalSpace ↔ ∀ φ, inner ℂ (testGradient φ) u = 0 := by
  constructor
  · intro hu φ
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (s := Set.range testGradient) ⟨φ, rfl⟩) hu
  · intro h a ha
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨φ, rfl⟩ := ha; exact h φ
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]

/-- `c = curl u` in distributions. For cyclic `(i,j,k)` this tests
`cᵢ = ∂ⱼ uₖ − ∂ₖ uⱼ` against every Schwartz function. -/
def WeakCurl (u c : Field) : Prop :=
  ∀ (i : Fin 3) (φ : Test),
    inner ℂ (φ.toLp 2 volume) (c i) =
      inner ℂ ((partialTest (i + 2) φ).toLp 2 volume) (u (i + 1)) -
      inner ℂ ((partialTest (i + 1) φ).toLp 2 volume) (u (i + 2))

/-- Membership in whole-space `H(curl)`. -/
def InHCurl (u : Field) : Prop := ∃ c, WeakCurl u c

private theorem scalar_eq_of_test {u v : ScalarL2}
    (h : ∀ φ : Test, inner ℂ (φ.toLp 2 volume) u = inner ℂ (φ.toLp 2 volume) v) : u = v := by
  apply ext_inner_left ℂ
  intro x
  refine (SchwartzMap.denseRange_toLpCLM (E := Space) (F := ℂ) (p := 2)
    (μ := volume) (by norm_num)).induction_on (p := fun t => inner ℂ t u = inner ℂ t v) x ?_ ?_
  · exact isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  · exact h

/-- A distributional curl, when represented in `L²`, has a unique representative class. -/
theorem WeakCurl.unique {u c d : Field} (hc : WeakCurl u c) (hd : WeakCurl u d) : c = d := by
  apply PiLp.ext
  intro i
  exact scalar_eq_of_test fun φ => (hc i φ).trans (hd i φ).symm

protected theorem WeakCurl.zero : WeakCurl 0 0 := by
  intro i φ
  simp

protected theorem WeakCurl.add {u c v d : Field} (hu : WeakCurl u c) (hv : WeakCurl v d) :
    WeakCurl (u + v) (c + d) := by
  intro i φ
  simp only [PiLp.add_apply, inner_add_right, hu i φ, hv i φ]
  abel

protected theorem WeakCurl.smul {u c : Field} (hu : WeakCurl u c) (a : ℂ) :
    WeakCurl (a • u) (a • c) := by
  intro i φ
  simp only [PiLp.smul_apply, inner_smul_right, hu i φ, mul_sub]

/-- Almost-everywhere multiplication by the reciprocal scalar permittivity.
Both fields are already `L²`; for admissible media the multiplier is bounded. -/
def InversePermittivity (ε : Space → ℝ) (c q : Field) : Prop :=
  ∀ i, ∀ᵐ x ∂(volume : Measure Space), q i x = ((ε x : ℂ))⁻¹ * c i x

protected theorem InversePermittivity.unique {ε : Space → ℝ} {c q r : Field}
    (hq : InversePermittivity ε c q) (hr : InversePermittivity ε c r) : q = r := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [hq i, hr i] with x hq hr
  exact hq.trans hr.symm

protected theorem InversePermittivity.zero (ε : Space → ℝ) : InversePermittivity ε 0 0 := by
  intro i
  simp

protected theorem InversePermittivity.add {ε : Space → ℝ} {c q d r : Field}
    (h : InversePermittivity ε c q) (k : InversePermittivity ε d r) :
    InversePermittivity ε (c + d) (q + r) := by
  intro i
  filter_upwards [Lp.coeFn_add (q i) (r i), Lp.coeFn_add (c i) (d i), h i, k i] with x hq hc h k
  simp only [PiLp.add_apply, hq, hc, Pi.add_apply, h, k, mul_add]

protected theorem InversePermittivity.smul {ε : Space → ℝ} {c q : Field}
    (h : InversePermittivity ε c q) (a : ℂ) : InversePermittivity ε (a • c) (a • q) := by
  intro i
  filter_upwards [Lp.coeFn_smul a (q i), Lp.coeFn_smul a (c i), h i] with x hq hc hx
  simp only [PiLp.smul_apply, hq, hc, Pi.smul_apply, smul_eq_mul, hx]
  ring

/-- Graph `Mε u = f` on solenoidal fields with `μ = 1`.
Here `c = curl u` belongs to `L²`, `q = ε⁻¹ c` belongs to `H(curl)`,
and `curl q = f` holds distributionally throughout `ℝ³`. -/
def MagneticGraph (ε : Space → ℝ) (u f : Solenoidal) : Prop :=
  ∃ c q : Field, WeakCurl u.val c ∧ InversePermittivity ε c q ∧ WeakCurl q f.val

/-- The domain of the unbounded magnetic operator. -/
def MagneticDomain (ε : Space → ℝ) : Set Solenoidal := {u | ∃ f, MagneticGraph ε u f}

theorem MagneticGraph.unique {ε : Space → ℝ} {u f g : Solenoidal}
    (hf : MagneticGraph ε u f) (hg : MagneticGraph ε u g) : f = g := by
  obtain ⟨c, q, hc, hq, hf⟩ := hf
  obtain ⟨d, r, hd, hr, hg⟩ := hg
  obtain rfl := hc.unique hd
  obtain rfl := hq.unique hr
  exact Subtype.ext (hf.unique hg)

protected theorem MagneticGraph.zero (ε : Space → ℝ) : MagneticGraph ε 0 0 :=
  ⟨0, 0, WeakCurl.zero, InversePermittivity.zero ε, WeakCurl.zero⟩

protected theorem MagneticGraph.add {ε : Space → ℝ} {u f v g : Solenoidal}
    (h : MagneticGraph ε u f) (k : MagneticGraph ε v g) : MagneticGraph ε (u + v) (f + g) := by
  obtain ⟨c, q, hc, hq, hf⟩ := h
  obtain ⟨d, r, hd, hr, hg⟩ := k
  exact ⟨c + d, q + r, hc.add hd, hq.add hr, hf.add hg⟩

protected theorem MagneticGraph.smul {ε : Space → ℝ} {u f : Solenoidal}
    (h : MagneticGraph ε u f) (a : ℂ) : MagneticGraph ε (a • u) (a • f) := by
  obtain ⟨c, q, hc, hq, hf⟩ := h
  exact ⟨a • c, a • q, hc.smul a, hq.smul a, hf.smul a⟩

/-- `f = (Mε − z) u`, written without extending `Mε` outside its domain. -/
def ShiftedGraph (ε : Space → ℝ) (z : ℝ) (u f : Solenoidal) : Prop :=
  MagneticGraph ε u (f + (z : ℂ) • u)

/-- The real resolvent consists of shifts whose inverse is a bounded, everywhere-defined
complex-linear map on the physical Hilbert space. The biconditional specifies both sides. -/
def RealResolvent (ε : Space → ℝ) (z : ℝ) : Prop :=
  ∃ R : Solenoidal →L[ℂ] Solenoidal, ∀ u f, ShiftedGraph ε z u f ↔ R f = u

/-- Spectrum restricted to the real energy axis. -/
def RealSpectrum (ε : Space → ℝ) : Set ℝ := {z | ¬ RealResolvent ε z}

protected theorem ShiftedGraph.add {ε : Space → ℝ} {z : ℝ} {u f v g : Solenoidal}
    (h : ShiftedGraph ε z u f) (k : ShiftedGraph ε z v g) :
    ShiftedGraph ε z (u + v) (f + g) := by
  unfold ShiftedGraph at *
  convert h.add k using 1
  rw [smul_add]
  abel

protected theorem ShiftedGraph.smul {ε : Space → ℝ} {z : ℝ} {u f : Solenoidal}
    (h : ShiftedGraph ε z u f) (a : ℂ) : ShiftedGraph ε z (a • u) (a • f) := by
  unfold ShiftedGraph at *
  simpa only [smul_add, smul_comm a (z : ℂ)] using h.smul a

/-- An analytic criterion for the actual resolvent. Every source must have exactly one
solution, and a uniform `L²` estimate must hold on the full operator domain. -/
theorem realResolvent_iff_solve_estimate (ε : Space → ℝ) (z : ℝ) :
    RealResolvent ε z ↔
      (∀ f, ∃! u, ShiftedGraph ε z u f) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ u f, ShiftedGraph ε z u f → ‖u‖ ≤ K * ‖f‖ := by
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨fun f => ⟨R f, (hR _ _).2 rfl, fun u hu => ((hR _ _).1 hu).symm⟩,
      ‖R‖, norm_nonneg _, ?_⟩
    intro u f h
    rw [← (hR _ _).1 h]
    exact R.le_opNorm f
  · rintro ⟨hsolve, K, _, hbound⟩
    classical
    let inv (f : Solenoidal) : Solenoidal := (hsolve f).choose
    have hinv (f : Solenoidal) : ShiftedGraph ε z (inv f) f := (hsolve f).choose_spec.1
    have huniq {u f : Solenoidal} (h : ShiftedGraph ε z u f) : u = inv f :=
      (hsolve f).choose_spec.2 u h
    let R : Solenoidal →ₗ[ℂ] Solenoidal := {
      toFun := inv
      map_add' := fun f g => (huniq ((hinv f).add (hinv g))).symm
      map_smul' := fun a f => (huniq ((hinv f).smul a)).symm }
    refine ⟨R.mkContinuous K (fun f => hbound _ _ (hinv f)), ?_⟩
    intro u f
    change ShiftedGraph ε z u f ↔ inv f = u
    exact ⟨fun h => (huniq h).symm, fun e => e ▸ hinv f⟩

/-- Vector test field and its classical curl in the ambient Hilbert space. -/
def testField (φ : Fin 3 → Test) : Field :=
  WithLp.toLp 2 (fun i => (φ i).toLp 2 volume)

def testCurl (φ : Fin 3 → Test) : Field :=
  WithLp.toLp 2 (fun i =>
    (partialTest (i + 1) (φ (i + 2))).toLp 2 volume -
    (partialTest (i + 2) (φ (i + 1))).toLp 2 volume)

/-- Distributional integration by parts for vector tests. -/
theorem WeakCurl.test_identity {u c : Field} (h : WeakCurl u c) (φ : Fin 3 → Test) :
    inner ℂ (testField φ) c = inner ℂ (testCurl φ) u := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  change inner ℂ ((φ 0).toLp 2 volume) (c 0) + inner ℂ ((φ 1).toLp 2 volume) (c 1) +
    inner ℂ ((φ 2).toLp 2 volume) (c 2) = _
  rw [h 0 (φ 0), h 1 (φ 1), h 2 (φ 2)]
  simp only [testCurl, inner_sub_left]
  simp only [show (0 + 1 : Fin 3) = 1 from rfl, show (0 + 2 : Fin 3) = 2 from rfl,
    show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl,
    show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl]
  abel

/-- A mixed partial of a smooth Schwartz test commutes with the other partial. -/
theorem partialTest_comm (i j : Fin 3) (φ : Test) :
    partialTest i (partialTest j φ) = partialTest j (partialTest i φ) := by
  ext x
  change fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single i 1) =
    fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single i 1)) x (Pi.single j 1)
  have hd := (SchwartzMap.fderivCLM ℝ Space ℂ φ).differentiableAt (x := x)
  change DifferentiableAt ℝ (fderiv ℝ φ) x at hd
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply, ContinuousLinearMap.comp_zero,
    zero_add, ContinuousLinearMap.flip_apply]
  exact ((φ.smooth 2).contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- The divergence of every `L²` distributional curl vanishes. -/
theorem WeakCurl.solenoidal {u c : Field} (h : WeakCurl u c) : c ∈ solenoidalSpace := by
  apply (mem_solenoidalSpace_iff _).2
  intro φ
  change inner ℂ (testField (fun i => partialTest i φ)) c = 0
  rw [h.test_identity]
  have hz : testCurl (fun i => partialTest i φ) = 0 := by
    apply PiLp.ext
    intro i
    change (partialTest (i + 1) (partialTest (i + 2) φ)).toLp 2 volume -
      (partialTest (i + 2) (partialTest (i + 1) φ)).toLp 2 volume = 0
    rw [partialTest_comm, sub_self]
  rw [hz, inner_zero_left]

/-- The operator graph gives the weak curl--curl equation on every smooth test field. -/
theorem MagneticGraph.test_identity {ε : Space → ℝ} {u f : Solenoidal}
    (h : MagneticGraph ε u f) :
    ∃ c q : Field, WeakCurl u.val c ∧ InversePermittivity ε c q ∧
      ∀ φ, inner ℂ (testField φ) f.val = inner ℂ (testCurl φ) q := by
  obtain ⟨c, q, hc, hq, hf⟩ := h
  exact ⟨c, q, hc, hq, hf.test_identity⟩

/-- The graph of the distributional curl on `L²` is closed. -/
theorem isClosed_weakCurl : IsClosed {p : Field × Field | WeakCurl p.1 p.2} := by
  change IsClosed {p : Field × Field | ∀ i φ, _}
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun φ => isClosed_eq ?_ ?_
  · exact continuous_const.inner ((PiLp.continuous_apply _ _ i).comp continuous_snd)
  · exact (continuous_const.inner ((PiLp.continuous_apply _ _ _).comp continuous_fst)).sub
      (continuous_const.inner ((PiLp.continuous_apply _ _ _).comp continuous_fst))

private theorem test_inner_partial (i : Fin 3) (φ ψ : Test) :
    inner ℂ (φ.toLp 2 volume) ((partialTest i ψ).toLp 2 volume) =
    -inner ℂ ((partialTest i φ).toLp 2 volume) (ψ.toLp 2 volume) := by
  rw [SchwartzMap.inner_toL2_toL2_eq φ (partialTest i ψ) volume,
    SchwartzMap.inner_toL2_toL2_eq (partialTest i φ) ψ volume]
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
  have e := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) φ ψ B (Pi.single i 1)
  simpa only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', Complex.conjCLE_apply,
    RCLike.inner_apply, mul_comm] using e

/-- Every vector Schwartz test is in `H(curl)` with its classical curl. -/
theorem weakCurl_testField (φ : Fin 3 → Test) : WeakCurl (testField φ) (testCurl φ) := by
  intro i ψ
  change inner ℂ (ψ.toLp 2 volume) (_ - _) = _
  rw [inner_sub_right, test_inner_partial, test_inner_partial]
  unfold testField
  abel

/-- The domain is a complex linear subspace equipped with the inherited `L²` norm. -/
def magneticDomainSubmodule (ε : Space → ℝ) : Submodule ℂ Solenoidal where
  carrier := MagneticDomain ε
  zero_mem' := ⟨0, MagneticGraph.zero ε⟩
  add_mem' := by
    rintro u v ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f + g, hf.add hg⟩
  smul_mem' := by
    rintro a u ⟨f, hf⟩
    exact ⟨a • f, hf.smul a⟩

/-- The unbounded magnetic Maxwell operator, defined precisely on its natural domain. -/
def magneticOperator (ε : Space → ℝ) : magneticDomainSubmodule ε →ₗ[ℂ] Solenoidal where
  toFun u := u.property.choose
  map_add' u v := by
    exact (u + v).property.choose_spec.unique (u.property.choose_spec.add v.property.choose_spec)
  map_smul' a u := by
    exact (a • u).property.choose_spec.unique (u.property.choose_spec.smul a)

theorem magneticGraph_on_domain (ε : Space → ℝ) (u : magneticDomainSubmodule ε) (f : Solenoidal) :
    MagneticGraph ε u.val f ↔ magneticOperator ε u = f := by
  exact ⟨fun h => u.property.choose_spec.unique h, fun h => h ▸ u.property.choose_spec⟩

/-- The operator `Mε − z` from its domain into the physical space. -/
def shiftedOperator (ε : Space → ℝ) (z : ℝ) : magneticDomainSubmodule ε →ₗ[ℂ] Solenoidal :=
  magneticOperator ε - (z : ℂ) • (magneticDomainSubmodule ε).subtype

theorem shiftedGraph_on_domain (ε : Space → ℝ) (z : ℝ) (u : magneticDomainSubmodule ε)
    (f : Solenoidal) : ShiftedGraph ε z u.val f ↔ shiftedOperator ε z u = f := by
  rw [ShiftedGraph, magneticGraph_on_domain]
  change magneticOperator ε u = f + (z : ℂ) • u.val ↔ magneticOperator ε u - (z : ℂ) • u.val = f
  exact sub_eq_iff_eq_add.symm

/-- Explicit operator version of the real resolvent: bijectivity on the declared domain,
with a uniform estimate for its inverse measured in the ambient `L²` norm. -/
theorem realResolvent_iff_shiftedOperator (ε : Space → ℝ) (z : ℝ) :
    RealResolvent ε z ↔ Function.Bijective (shiftedOperator ε z) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ u : magneticDomainSubmodule ε, ‖u.val‖ ≤ K * ‖shiftedOperator ε z u‖ := by
  rw [realResolvent_iff_solve_estimate]
  constructor
  · rintro ⟨hsolve, K, hK, hbound⟩
    refine ⟨⟨?_, ?_⟩, K, hK, fun u => hbound _ _ ((shiftedGraph_on_domain _ _ _ _).2 rfl)⟩
    · intro u v huv
      apply Subtype.ext
      exact (hsolve (shiftedOperator ε z v)).unique
        ((shiftedGraph_on_domain _ _ _ _).2 huv) ((shiftedGraph_on_domain _ _ _ _).2 rfl)
    · intro f
      obtain ⟨u, hu, _⟩ := hsolve f
      let v : magneticDomainSubmodule ε := ⟨u, f + (z : ℂ) • u, hu⟩
      exact ⟨v, (shiftedGraph_on_domain ε z v f).1 hu⟩
  · rintro ⟨⟨hinj, hsurj⟩, K, hK, hbound⟩
    refine ⟨?_, K, hK, ?_⟩
    · intro f
      obtain ⟨v, hv⟩ := hsurj f
      refine ⟨v.val, (shiftedGraph_on_domain _ _ _ _).2 hv, ?_⟩
      intro u hu
      let w : magneticDomainSubmodule ε := ⟨u, f + (z : ℂ) • u, hu⟩
      exact congrArg Subtype.val (hinj (((shiftedGraph_on_domain ε z w f).1 hu).trans hv.symm))
    · intro u f hu
      let v : magneticDomainSubmodule ε := ⟨u, f + (z : ℂ) • u, hu⟩
      simpa only [(shiftedGraph_on_domain ε z v f).1 hu] using hbound v

/-- An actual resolvent point certifies closedness of the unbounded operator graph. -/
theorem isClosed_magneticGraph_of_realResolvent {ε : Space → ℝ} {z : ℝ} (hz : RealResolvent ε z) :
    IsClosed {p : Solenoidal × Solenoidal | MagneticGraph ε p.1 p.2} := by
  obtain ⟨R, hR⟩ := hz
  have hset : {p : Solenoidal × Solenoidal | MagneticGraph ε p.1 p.2} =
      {p | R (p.2 - (z : ℂ) • p.1) = p.1} := by
    ext p
    simpa only [Set.mem_setOf_eq, ShiftedGraph, sub_add_cancel] using
      hR p.1 (p.2 - (z : ℂ) • p.1)
  rw [hset]
  exact isClosed_eq (R.continuous.comp (continuous_snd.sub (continuous_const.smul continuous_fst)))
    continuous_fst

private theorem InversePermittivity.scale {ε : Space → ℝ} {c q : Field}
    (h : InversePermittivity ε c q) (a : ℝ) :
    InversePermittivity (fun x => a * ε x) c ((a : ℂ)⁻¹ • q) := by
  intro i
  filter_upwards [Lp.coeFn_smul (a : ℂ)⁻¹ (q i), h i] with x hsmul hx
  simp only [PiLp.smul_apply, hsmul, Pi.smul_apply, smul_eq_mul, hx, Complex.ofReal_mul,
    mul_inv_rev]
  ring

private theorem MagneticGraph.scale {ε : Space → ℝ} {u f : Solenoidal}
    (h : MagneticGraph ε u f) (a : ℝ) :
    MagneticGraph (fun x => a * ε x) u ((a : ℂ)⁻¹ • f) := by
  obtain ⟨c, q, hc, hq, hf⟩ := h
  exact ⟨c, (a : ℂ)⁻¹ • q, hc, hq.scale a, hf.smul _⟩

/-- Scaling the dielectric by a real constant scales the magnetic operator by its reciprocal. -/
theorem magneticGraph_scale_iff (ε : Space → ℝ) {a : ℝ} (ha : a ≠ 0) (u f : Solenoidal) :
    MagneticGraph (fun x => a * ε x) u f ↔ MagneticGraph ε u ((a : ℂ) • f) := by
  have hc : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  constructor
  · intro h
    simpa only [Complex.ofReal_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ ha, one_mul] using
      h.scale a⁻¹
  · intro h
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h.scale a

/-- The shifted differential equation transforms both the source and its spectral parameter. -/
theorem shiftedGraph_scale_iff (ε : Space → ℝ) {a : ℝ} (ha : a ≠ 0) (z : ℝ)
    (u f : Solenoidal) : ShiftedGraph (fun x => a * ε x) z u f ↔
      ShiftedGraph ε (a * z) u ((a : ℂ) • f) := by
  simp only [ShiftedGraph, magneticGraph_scale_iff ε ha, smul_add, smul_smul, Complex.ofReal_mul]

/-- Exact scaling law for the whole-space resolvent; it includes its boundedness and surjectivity. -/
theorem realResolvent_scale_iff (ε : Space → ℝ) {a : ℝ} (ha : a ≠ 0) (z : ℝ) :
    RealResolvent (fun x => a * ε x) z ↔ RealResolvent ε (a * z) := by
  have hc : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨(a : ℂ)⁻¹ • R, fun u f => ?_⟩
    have e := (shiftedGraph_scale_iff ε ha z u ((a : ℂ)⁻¹ • f)).symm.trans
      (hR u ((a : ℂ)⁻¹ • f))
    simpa only [smul_smul, mul_inv_cancel₀ hc, one_smul, map_smul, ContinuousLinearMap.smul_apply] using e
  · rintro ⟨R, hR⟩
    refine ⟨(a : ℂ) • R, fun u f => ?_⟩
    rw [shiftedGraph_scale_iff ε ha, hR, map_smul, ContinuousLinearMap.smul_apply]

/-- The real squared-frequency spectrum of `aε` is the inverse image of the spectrum of `ε`
under multiplication by `a`. In particular positive rescalings preserve spectral gaps. -/
theorem realSpectrum_scale (ε : Space → ℝ) {a : ℝ} (ha : a ≠ 0) :
    RealSpectrum (fun x => a * ε x) = (fun z => a * z) ⁻¹' RealSpectrum ε := by
  ext z
  exact not_congr (realResolvent_scale_iff ε ha z)

end Maxwell
