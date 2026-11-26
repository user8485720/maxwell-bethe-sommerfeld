import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Whole-space magnetic Maxwell operator in finite spatial dimension

The magnetic unknown is a closed two-form. Ordered pairs index its ambient
matrix of coefficients. On the alternating subspace the inherited Hilbert norm
is the standard two-form norm multiplied by √2, which does not change the
bounded inverse condition.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 200000

namespace MaxwellND

open MeasureTheory
open scoped SchwartzMap BigOperators

abbrev Space (n : ℕ) := Fin n → ℝ
abbrev ScalarL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Space n))
abbrev OneForm (n : ℕ) := PiLp 2 (fun _ : Fin n => ScalarL2 n)
/-- Ambient coefficient matrices. The physical submodule imposes alternating
coefficients as well as distributional closedness. -/
abbrev TwoForm (n : ℕ) := PiLp 2 (fun _ : Fin n × Fin n => ScalarL2 n)
abbrev Test (n : ℕ) := SchwartzMap (Space n) ℂ

variable {n : ℕ}

/-- Directional derivative of a Schwartz test along the coordinate axis. -/
def partialTest (i : Fin n) (φ : Test n) : Test n :=
  SchwartzMap.evalCLM ℝ (Space n) ℂ (Pi.single i 1)
    (SchwartzMap.fderivCLM ℝ (Space n) ℂ φ)

def testPairing (φ : Test n) (u : ScalarL2 n) : ℂ :=
  inner ℂ (φ.toLp 2 volume) u

theorem testPairing_add (φ : Test n) (u v : ScalarL2 n) :
    testPairing φ (u + v) = testPairing φ u + testPairing φ v := inner_add_right _ _ _

theorem testPairing_smul (φ : Test n) (a : ℂ) (u : ScalarL2 n) :
    testPairing φ (a • u) = a * testPairing φ u := inner_smul_right _ _ _

theorem testPairing_neg (φ : Test n) (u : ScalarL2 n) :
    testPairing φ (-u) = -testPairing φ u := inner_neg_right _ _

/-- The coordinate identities for an alternating matrix of two-form
coefficients whose distributional exterior derivative vanishes. -/
def Closed (B : TwoForm n) : Prop :=
  (∀ i j, B (i, j) = -B (j, i)) ∧
  ∀ (i j k : Fin n) (φ : Test n),
    testPairing (partialTest i φ) (B (j, k)) +
      testPairing (partialTest j φ) (B (k, i)) +
      testPairing (partialTest k φ) (B (i, j)) = 0

def closedTwoFormSpace (n : ℕ) : Submodule ℂ (TwoForm n) where
  carrier := {B | Closed B}
  zero_mem' := by
    constructor
    · intro i j
      simp
    · intro i j k φ
      simp [testPairing]
  add_mem' := by
    intro A B hA hB
    have hA : Closed A := hA
    have hB : Closed B := hB
    constructor
    · intro i j
      change A (i,j) + B (i,j) = -(A (j,i) + B (j,i))
      rw [hA.1 i j, hB.1 i j, neg_add]
    · intro i j k φ
      simp only [PiLp.add_apply, testPairing_add]
      linear_combination hA.2 i j k φ + hB.2 i j k φ
  smul_mem' := by
    intro a A hA
    have hA : Closed A := hA
    constructor
    · intro i j
      change a • A (i,j) = -(a • A (j,i))
      rw [hA.1 i j, smul_neg]
    · intro i j k φ
      simp only [PiLp.smul_apply, testPairing_smul]
      rw [← mul_add, ← mul_add]
      simpa only [mul_zero] using
        congrArg (fun t : ℂ => a * t) (hA.2 i j k φ)

abbrev ClosedTwoForm (n : ℕ) := ↥(closedTwoFormSpace n)

theorem mem_closedTwoFormSpace_iff (B : TwoForm n) :
    B ∈ closedTwoFormSpace n ↔ Closed B := Iff.rfl


private theorem isClosed_forall_eq {ι : Type*} {P : ι → TwoForm n → Prop}
    (h : ∀ i, IsClosed {B | P i B}) : IsClosed {B | ∀ i, P i B} := by
  rw [← Set.iInter_setOf]
  exact isClosed_iInter h

theorem isClosed_closedTwoFormSpace :
    IsClosed (closedTwoFormSpace n : Set (TwoForm n)) := by
  change IsClosed ({B : TwoForm n | ∀ i j : Fin n, B (i, j) = -B (j, i)} ∩
    {B : TwoForm n | ∀ (i j k : Fin n) (φ : Test n),
      testPairing (partialTest i φ) (B (j, k)) +
        testPairing (partialTest j φ) (B (k, i)) +
        testPairing (partialTest k φ) (B (i, j)) = 0})
  apply IsClosed.inter
  · refine isClosed_forall_eq fun i => isClosed_forall_eq fun j => ?_
    exact isClosed_eq (PiLp.continuous_apply 2 _ (i, j)) (PiLp.continuous_apply 2 _ (j, i)).neg
  · refine isClosed_forall_eq fun i => isClosed_forall_eq fun j =>
      isClosed_forall_eq fun k => isClosed_forall_eq fun φ => ?_
    have h (ψ : Test n) (ij : Fin n × Fin n) :
        Continuous (fun B : TwoForm n => testPairing ψ (B ij)) :=
      continuous_const.inner (PiLp.continuous_apply 2 _ ij)
    exact isClosed_eq (((h _ _).add (h _ _)).add (h _ _)) continuous_const

instance : CompleteSpace (ClosedTwoForm n) :=
  isClosed_closedTwoFormSpace.isComplete.completeSpace_coe

/-- \(B_{ij}=\partial_i E_j-\partial_j E_i\), with derivatives transferred
to the Schwartz test. -/
def WeakExterior (E : OneForm n) (B : TwoForm n) : Prop :=
  ∀ (i j : Fin n) (φ : Test n),
    testPairing φ (B (i,j)) =
      testPairing (partialTest j φ) (E i) - testPairing (partialTest i φ) (E j)

/-- \(E_j=-\sum_i\partial_i B_{ij}\), the Euclidean codifferential. -/
def WeakCodifferential (B : TwoForm n) (E : OneForm n) : Prop :=
  ∀ (j : Fin n) (φ : Test n),
    testPairing φ (E j) = ∑ i, testPairing (partialTest i φ) (B (i,j))

private theorem scalar_eq_of_test {u v : ScalarL2 n}
    (h : ∀ φ : Test n, testPairing φ u = testPairing φ v) : u = v := by
  apply ext_inner_left ℂ
  intro x
  refine (SchwartzMap.denseRange_toLpCLM (E := Space n) (F := ℂ) (p := 2)
    (μ := volume) (by norm_num)).induction_on (p := fun t => inner ℂ t u = inner ℂ t v) x ?_ ?_
  · exact isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  · exact h

theorem WeakExterior.unique {E : OneForm n} {B A : TwoForm n}
    (hB : WeakExterior E B) (hA : WeakExterior E A) : B = A := by
  apply PiLp.ext
  rintro ⟨i,j⟩
  exact scalar_eq_of_test fun φ => (hB i j φ).trans (hA i j φ).symm

theorem WeakCodifferential.unique {B : TwoForm n} {E F : OneForm n}
    (hE : WeakCodifferential B E) (hF : WeakCodifferential B F) : E = F := by
  apply PiLp.ext
  intro j
  exact scalar_eq_of_test fun φ => (hE j φ).trans (hF j φ).symm

protected theorem WeakExterior.zero : WeakExterior (0 : OneForm n) 0 := by
  intro i j φ
  simp [testPairing]

protected theorem WeakExterior.add {E F : OneForm n} {B A : TwoForm n}
    (h : WeakExterior E B) (k : WeakExterior F A) :
    WeakExterior (E + F) (B + A) := by
  intro i j φ
  simp only [PiLp.add_apply, testPairing_add, h i j φ, k i j φ]
  abel

protected theorem WeakExterior.smul {E : OneForm n} {B : TwoForm n}
    (h : WeakExterior E B) (a : ℂ) : WeakExterior (a • E) (a • B) := by
  intro i j φ
  simp only [PiLp.smul_apply, testPairing_smul, h i j φ, mul_sub]

protected theorem WeakCodifferential.zero : WeakCodifferential (0 : TwoForm n) 0 := by
  intro j φ
  simp [testPairing]

protected theorem WeakCodifferential.add {B A : TwoForm n} {E F : OneForm n}
    (h : WeakCodifferential B E) (k : WeakCodifferential A F) :
    WeakCodifferential (B + A) (E + F) := by
  intro j φ
  simp only [PiLp.add_apply, testPairing_add, h j φ, k j φ, Finset.sum_add_distrib]

protected theorem WeakCodifferential.smul {B : TwoForm n} {E : OneForm n}
    (h : WeakCodifferential B E) (a : ℂ) :
    WeakCodifferential (a • B) (a • E) := by
  intro j φ
  simp only [PiLp.smul_apply, testPairing_smul, h j φ, Finset.mul_sum]

/-- A mixed partial of a smooth Schwartz test commutes with the other partial. -/
theorem partialTest_comm (i j : Fin n) (φ : Test n) :
    partialTest i (partialTest j φ) = partialTest j (partialTest i φ) := by
  ext x
  change fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single i 1) =
    fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single i 1)) x (Pi.single j 1)
  have hd := (SchwartzMap.fderivCLM ℝ (Space n) ℂ φ).differentiableAt (x := x)
  change DifferentiableAt ℝ (fderiv ℝ φ) x at hd
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply, ContinuousLinearMap.comp_zero,
    zero_add, ContinuousLinearMap.flip_apply]
  exact ((φ.smooth 2).contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _


/-- The distributional exterior derivative is alternating and closed. -/
theorem WeakExterior.closed {E : OneForm n} {B : TwoForm n}
    (h : WeakExterior E B) : Closed B := by
  constructor
  · intro i j
    apply scalar_eq_of_test
    intro φ
    rw [testPairing_neg, h i j φ, h j i φ]
    abel
  · intro i j k φ
    rw [h j k (partialTest i φ), h k i (partialTest j φ), h i j (partialTest k φ)]
    rw [partialTest_comm k i, partialTest_comm j i, partialTest_comm k j]
    abel

/-- Almost-everywhere multiplication by the reciprocal scalar permittivity.
Both fields are already `L²`; for admissible media the multiplier is bounded. -/
def InversePermittivity (ε : Space n → ℝ) (c q : OneForm n) : Prop :=
  ∀ i, ∀ᵐ x ∂(volume : Measure (Space n)), q i x = ((ε x : ℂ))⁻¹ * c i x

protected theorem InversePermittivity.unique {ε : Space n → ℝ} {c q r : OneForm n}
    (hq : InversePermittivity ε c q) (hr : InversePermittivity ε c r) : q = r := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [hq i, hr i] with x hq hr
  exact hq.trans hr.symm

protected theorem InversePermittivity.zero (ε : Space n → ℝ) : InversePermittivity ε 0 0 := by
  intro i
  simp

protected theorem InversePermittivity.add {ε : Space n → ℝ} {c q d r : OneForm n}
    (h : InversePermittivity ε c q) (k : InversePermittivity ε d r) :
    InversePermittivity ε (c + d) (q + r) := by
  intro i
  filter_upwards [Lp.coeFn_add (q i) (r i), Lp.coeFn_add (c i) (d i), h i, k i] with x hq hc h k
  simp only [PiLp.add_apply, hq, hc, Pi.add_apply, h, k, mul_add]

protected theorem InversePermittivity.smul {ε : Space n → ℝ} {c q : OneForm n}
    (h : InversePermittivity ε c q) (a : ℂ) : InversePermittivity ε (a • c) (a • q) := by
  intro i
  filter_upwards [Lp.coeFn_smul a (q i), Lp.coeFn_smul a (c i), h i] with x hq hc hx
  simp only [PiLp.smul_apply, hq, hc, Pi.smul_apply, smul_eq_mul, hx]
  ring

/-- Graph `Mε u = f` on closed two-forms with `μ = 1`.
Here `c = δu` belongs to `L²`, `q = ε⁻¹ c`, and `dq = f` holds distributionally throughout the whole space. -/
def MagneticGraph (ε : Space n → ℝ) (u f : ClosedTwoForm n) : Prop :=
  ∃ c q : OneForm n, WeakCodifferential u.val c ∧ InversePermittivity ε c q ∧ WeakExterior q f.val

/-- The domain of the unbounded magnetic operator. -/
def MagneticDomain (ε : Space n → ℝ) : Set (ClosedTwoForm n) := {u | ∃ f, MagneticGraph ε u f}

theorem MagneticGraph.unique {ε : Space n → ℝ} {u f g : ClosedTwoForm n}
    (hf : MagneticGraph ε u f) (hg : MagneticGraph ε u g) : f = g := by
  obtain ⟨c, q, hc, hq, hf⟩ := hf
  obtain ⟨d, r, hd, hr, hg⟩ := hg
  obtain rfl := hc.unique hd
  obtain rfl := hq.unique hr
  exact Subtype.ext (hf.unique hg)

protected theorem MagneticGraph.zero (ε : Space n → ℝ) : MagneticGraph ε 0 0 :=
  ⟨0, 0, WeakCodifferential.zero, InversePermittivity.zero ε, WeakExterior.zero⟩

protected theorem MagneticGraph.add {ε : Space n → ℝ} {u f v g : ClosedTwoForm n}
    (h : MagneticGraph ε u f) (k : MagneticGraph ε v g) : MagneticGraph ε (u + v) (f + g) := by
  obtain ⟨c, q, hc, hq, hf⟩ := h
  obtain ⟨d, r, hd, hr, hg⟩ := k
  exact ⟨c + d, q + r, hc.add hd, hq.add hr, hf.add hg⟩

protected theorem MagneticGraph.smul {ε : Space n → ℝ} {u f : ClosedTwoForm n}
    (h : MagneticGraph ε u f) (a : ℂ) : MagneticGraph ε (a • u) (a • f) := by
  obtain ⟨c, q, hc, hq, hf⟩ := h
  exact ⟨a • c, a • q, hc.smul a, hq.smul a, hf.smul a⟩

/-- `f = (Mε − z) u`, written without extending `Mε` outside its domain. -/
def ShiftedGraph (ε : Space n → ℝ) (z : ℝ) (u f : ClosedTwoForm n) : Prop :=
  MagneticGraph ε u (f + (z : ℂ) • u)

/-- The real resolvent consists of shifts whose inverse is a bounded, everywhere-defined
complex-linear map on the physical Hilbert space. The biconditional specifies both sides. -/
def RealResolvent (ε : Space n → ℝ) (z : ℝ) : Prop :=
  ∃ R : ClosedTwoForm n →L[ℂ] ClosedTwoForm n, ∀ u f, ShiftedGraph ε z u f ↔ R f = u

/-- Spectrum restricted to the real energy axis. -/
def RealSpectrum (ε : Space n → ℝ) : Set ℝ := {z | ¬ RealResolvent ε z}

protected theorem ShiftedGraph.add {ε : Space n → ℝ} {z : ℝ} {u f v g : ClosedTwoForm n}
    (h : ShiftedGraph ε z u f) (k : ShiftedGraph ε z v g) :
    ShiftedGraph ε z (u + v) (f + g) := by
  unfold ShiftedGraph at *
  convert h.add k using 1
  rw [smul_add]
  abel

protected theorem ShiftedGraph.smul {ε : Space n → ℝ} {z : ℝ} {u f : ClosedTwoForm n}
    (h : ShiftedGraph ε z u f) (a : ℂ) : ShiftedGraph ε z (a • u) (a • f) := by
  unfold ShiftedGraph at *
  simpa only [smul_add, smul_comm a (z : ℂ)] using h.smul a

/-- An analytic criterion for the actual resolvent. Every source must have exactly one
solution, and a uniform `L²` estimate must hold on the full operator domain. -/
theorem realResolvent_iff_solve_estimate (ε : Space n → ℝ) (z : ℝ) :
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
    let inv (f : ClosedTwoForm n) : ClosedTwoForm n := (hsolve f).choose
    have hinv (f : ClosedTwoForm n) : ShiftedGraph ε z (inv f) f := (hsolve f).choose_spec.1
    have huniq {u f : ClosedTwoForm n} (h : ShiftedGraph ε z u f) : u = inv f :=
      (hsolve f).choose_spec.2 u h
    let R : ClosedTwoForm n →ₗ[ℂ] ClosedTwoForm n := {
      toFun := inv
      map_add' := fun f g => (huniq ((hinv f).add (hinv g))).symm
      map_smul' := fun a f => (huniq ((hinv f).smul a)).symm }
    refine ⟨R.mkContinuous K (fun f => hbound _ _ (hinv f)), ?_⟩
    intro u f
    change ShiftedGraph ε z u f ↔ inv f = u
    exact ⟨fun h => (huniq h).symm, fun e => e ▸ hinv f⟩

end MaxwellND
