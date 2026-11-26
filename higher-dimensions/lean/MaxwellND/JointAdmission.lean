import MaxwellND.BlochSeparation
import MaxwellND.PoleCover
import Maxwell.HillExistence

/-! Joint axial spectral tuples and their realization as one-dimensional Hill solutions. -/

noncomputable section
namespace MaxwellND

open scoped Function InnerProductSpace
variable {n : ℕ}

section Axial
variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The one-coordinate Schrödinger operator as a real linear map on smooth functions. -/
def axialMap (P : PartialDerivatives n A) (V : Vector n A) (l : Vector n ℝ) (t : ℝ) (i : Fin n) :
    A →ₗ[ℝ] A where
  toFun := axialOperator P V l t i
  map_add' f g := by simp only [axialOperator, map_add]; ring
  map_smul' r f := by
    simp only [axialOperator, Derivation.map_smul, RingHom.id_apply]
    simp only [Algebra.smul_def]
    ring

/-- Axial potentials make the Schrödinger operators commute on the full
smooth domain, including the singular values of the hidden-symmetry parameter. -/
theorem axialMap_commute (P : PartialDerivatives n A) (V : Vector n A) (hV : Axial P V)
    (l : Vector n ℝ) (t : ℝ) (i j : Fin n) : Commute (axialMap P V l t i) (axialMap P V l t j) := by
  by_cases eq : i = j
  · rw [eq]
  apply LinearMap.ext
  intro f
  change axialOperator P V l t i (axialOperator P V l t j f) =
      axialOperator P V l t j (axialOperator P V l t i f)
  have hd (i j : Fin n) (h : i ≠ j) : P.partialD i (c (t-l j) * V j) = 0 := by
    simp only [Derivation.leibniz, Derivation.map_algebraMap, hV i j h, smul_eq_mul, mul_zero, add_zero]
  have hp (i j : Fin n) (h : i ≠ j) (g : A) :
      P.partialD i (c (t-l j) * V j * g) = c (t-l j) * V j * P.partialD i g := by
    rw [Derivation.leibniz, hd i j h, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  simp only [axialOperator, map_sub (P.partialD i), map_sub (P.partialD j),
    map_neg (P.partialD i), map_neg (P.partialD j), hp i j eq, hp j i (Ne.symm eq), P.commute i j]
  ring

/-- Solutions of the scalar total-energy equation inside a Bloch function space. -/
def axialEnergySpace (P : PartialDerivatives n A) (V : Vector n A) (l : Vector n ℝ) (t b : ℝ)
    (U : Submodule ℝ A) : Submodule ℝ A :=
  U ⊓ Module.End.eigenspace (∑ i, axialMap P V l t i) b

theorem mem_axialEnergySpace {P : PartialDerivatives n A} {V : Vector n A} {l : Vector n ℝ}
    {t b : ℝ} {U : Submodule ℝ A} {f : A} : f ∈ axialEnergySpace P V l t b U ↔
      f ∈ U ∧ (∑ i, axialOperator P V l t i f) = b • f := by
  change (f ∈ U ∧ f ∈ Module.End.eigenspace (∑ i, axialMap P V l t i) b) ↔ _
  rw [Module.End.mem_eigenspace_iff, LinearMap.sum_apply]
  rfl

/-- Each axial operator preserves the total-energy eigenspace whenever it preserves
the Bloch condition. -/
theorem axialMap_mem_energySpace (P : PartialDerivatives n A) (V : Vector n A) (hV : Axial P V)
    (l : Vector n ℝ) (t b : ℝ) (U : Submodule ℝ A) (hU : ∀ i, ∀ f ∈ U, axialMap P V l t i f ∈ U)
    {f : A} (hf : f ∈ axialEnergySpace P V l t b U) (i : Fin n) :
    axialMap P V l t i f ∈ axialEnergySpace P V l t b U := by
  have h := (mem_axialEnergySpace.mp hf).2
  refine mem_axialEnergySpace.mpr ⟨hU i f hf.1, ?_⟩
  change (∑ j, axialMap P V l t j (axialMap P V l t i f)) = _
  have he (j : Fin n) : axialMap P V l t j (axialMap P V l t i f) =
      axialMap P V l t i (axialMap P V l t j f) :=
    DFunLike.congr_fun (axialMap_commute P V hV l t j i).eq f
  simp only [he, ← map_sum]
  change axialMap P V l t i (∑ j, axialOperator P V l t j f) = _
  rw [h, map_smul]

end Axial

namespace Smooth

open Maxwell

private def axisLine (i : Fin n) (x : (X n)) (s : ℝ) : (X n) := x + (s - x i) • dir i

private theorem axisLine_coord (i : Fin n) (x : (X n)) (s : ℝ) : axisLine i x s i = s := by
  simp [axisLine, dir]

private theorem axisLine_shift (i : Fin n) (x : (X n)) (s T : ℝ) :
    axisLine i x (s+T) = axisLine i x s + T • dir i := by
  rw [axisLine, axisLine, show s + T - x i = (s - x i) + T by ring, add_smul, add_assoc]

private theorem hasDerivAt_axisLine (i : Fin n) (x : (X n)) (s : ℝ) :
    HasDerivAt (axisLine i x) (dir i) s := by
  change HasDerivAt (fun t : ℝ => x + (t - x i) • dir i) (dir i) s
  simpa only [id_eq, one_smul] using
    ((((hasDerivAt_id s).sub_const (x i)).smul_const (dir i)).const_add x)

private theorem hasDerivAt_slice (g : (A n)) (i : Fin n) (x : (X n)) (s : ℝ) :
    HasDerivAt (fun r => g.val (axisLine i x r)) ((partialDer i g).val (axisLine i x s)) s :=
  (differentiable g _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_axisLine i x s)

/-- An axial differential equation on a nonzero multidimensional Bloch function forces
the exact fixed-phase Hill discriminant on the line. The slice passes through any point
at which the field is nonzero. -/
theorem discriminant_of_axial_equation {T θ : ℝ} (hT : 0 < T) (i : Fin n)
    (q : ℝ → ℝ) (hq : Continuous q) (hp : Function.Periodic q T)
    (g : (A n)) (hg : g ≠ 0)
    (hphase : ∀ x, g.val (x + T • dir i) = Complex.exp ((θ : ℂ) * Complex.I) * g.val x)
    (heq : ∀ x : (X n), (partialDer i (partialDer i g)).val x = (q (x i) : ℂ) * g.val x) :
    Hill.discriminant hq hT hp = 2 * Real.cos θ := by
  obtain ⟨x, hx⟩ : ∃ x : (X n), g.val x ≠ 0 := by
    by_contra! h
    exact hg (Subtype.ext (funext h))
  let y : Hill.Solution q :=
    { u := fun s => g.val (axisLine i x s)
      du := fun s => (partialDer i g).val (axisLine i x s)
      hu := hasDerivAt_slice g i x
      hdu := fun s => by
        simpa only [heq, axisLine_coord] using hasDerivAt_slice (partialDer i g) i x s }
  let ρ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hy : ∀ s : ℝ, y.u (s+T) = ρ * y.u s := fun s => by
    change g.val (axisLine i x (s+T)) = ρ * g.val (axisLine i x s)
    rw [axisLine_shift, hphase]
  have hyd (s : ℝ) : y.du (s+T) = ρ * y.du s := by
    have h₁ : HasDerivAt (fun t => y.u (t + T)) (y.du (s+T)) s := (y.hu (s+T)).comp_add_const s T
    rw [show (fun t => y.u (t + T)) = (fun t => ρ * y.u t) from funext hy] at h₁
    exact h₁.unique ((y.hu s).const_mul ρ)
  refine (Hill.fixed_phase_of_continuous_criterion hq hT hp θ).mpr ⟨y, ?_, ?_⟩
  · intro h0
    obtain ⟨b,hb⟩ := Hill.exists_normalized_pair hq hT hp
    have hs := Hill.state_eq_transfer b hb y (x i)
    rw [h0, Matrix.mulVec_zero] at hs
    have hz := congrFun hs 0
    change g.val (axisLine i x (x i)) = 0 at hz
    exact hx (by simpa [axisLine] using hz)
  · intro s
    funext j
    fin_cases j
    · exact hy s
    · exact hyd s

/-- For a genuine coordinate potential the axial Schrödinger eigenrelation gives the
Hill coefficient with the sign convention used by the Maxwell separation. -/
theorem discriminant_of_axial_eigenfunction {T θ t μ : ℝ} (hT : 0 < T) (i : Fin n)
    (l : Vector n ℝ) (V : Vector n (A n)) (v : ℝ → ℝ) (hv : Continuous v) (hp : Function.Periodic v T)
    (hV : ∀ x, (V i).val x = (v (x i) : ℂ))
    (g : (A n)) (hg : g ≠ 0)
    (hphase : ∀ x, g.val (x + T • dir i) = Complex.exp ((θ : ℂ) * Complex.I) * g.val x)
    (he : axialOperator (calculus n) V l t i g = c μ * g) :
    Hill.discriminant (q := fun s => -(t-l i) * v s - μ) (by fun_prop) hT
      (fun s => by simp only [hp s]) = 2 * Real.cos θ := by
  apply discriminant_of_axial_equation hT i _ _ _ g hg hphase
  intro x
  have hx := congrArg (fun f : (A n) => f.val x) he
  change -((partialDer i (partialDer i g)).val x) - ((t - l i : ℝ) : ℂ) *
    (V i).val x * g.val x = (μ : ℂ) * g.val x at hx
  rw [hV] at hx
  push_cast at hx ⊢
  linear_combination -hx

/-- A joint eigenvector can be chosen so that its tuple satisfies every scalar linear
relation obeyed by the axial operators on the given vector. -/
theorem joint_levels_of_relations {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (T : Fin n → H →ₗ[ℝ] H) (hs : ∀ i, (T i).IsSymmetric)
    (hc : Pairwise (Commute on T)) {f : H} (hf : f ≠ 0) :
    ∃ (μ : Fin n → ℝ) (g : H), g ≠ 0 ∧ (∀ i, T i g = μ i • g) ∧
      ∀ (w : Fin n → ℝ) (b : ℝ), (∑ i, w i • T i f) = b • f → (∑ i, w i * μ i) = b := by
  classical
  let S (μ : Fin n → ℝ) : Submodule ℝ H := ⨅ i, Module.End.eigenspace (T i) (μ i)
  have htop : (⨆ μ, S μ) = ⊤ := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hs hc
  obtain ⟨μ,g,hg,hgf⟩ : ∃ μ, ∃ g ∈ S μ, inner ℝ g f ≠ 0 := by
    by_contra! hall
    have hor : f ∈ ⨅ μ, (S μ)ᗮ := (Submodule.mem_iInf _).mpr fun μ => ((S μ).mem_orthogonal _).mpr (hall μ)
    rw [Submodule.iInf_orthogonal, htop, Submodule.top_orthogonal_eq_bot] at hor
    exact hf hor
  have he (i : Fin n) : T i g = μ i • g := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hg i)
  refine ⟨μ,g,fun h => hgf (by rw [h, inner_zero_left]),he,?_⟩
  intro w b h
  have h' := congrArg (inner ℝ g) h
  have hi (i : Fin n) : inner ℝ g (w i • T i f) = (w i * μ i) * inner ℝ g f := by
    rw [real_inner_smul_right, ← hs i, he, real_inner_smul_left, mul_assoc]
  rw [inner_sum, real_inner_smul_right] at h'
  simp only [hi, ← Finset.sum_mul] at h'
  exact mul_right_cancel₀ hgf h'

/-- Common eigenlevels of the smooth axial operators satisfy the actual Hill phase equations
and all linear energy constraints of the original scalar field. The finite-dimensional
invariant realization and its symmetry are the remaining analytic inputs. -/
theorem exists_hill_levels_of_realization {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (T : Fin n → H →ₗ[ℝ] H) (hs : ∀ i, (T i).IsSymmetric)
    (hc : Pairwise (Commute on T)) (J : H →ₗ[ℝ] (A n)) (hJ : Function.Injective J)
    {P t : ℝ} (hP : 0 < P) (θ l : Vector n ℝ) (V : Vector n (A n)) (v : Fin n → ℝ → ℝ)
    (hv : ∀ i, Continuous (v i)) (hp : ∀ i, Function.Periodic (v i) P)
    (hV : ∀ i x, (V i).val x = (v i (x i) : ℂ))
    (hphase : ∀ g i x, (J g).val (x + P • dir i) =
      Complex.exp ((θ i : ℂ) * Complex.I) * (J g).val x)
    (hax : ∀ g i, J (T i g) = axialOperator (calculus n) V l t i (J g)) {f : H} (hf : f ≠ 0) :
    ∃ μ : Fin n → ℝ,
      (∀ i, Hill.discriminant (q := fun s => -(t-l i) * v i s - μ i)
        (by fun_prop (disch := exact hv _)) hP (fun s => by simp only [hp i s]) =
        2 * Real.cos (θ i)) ∧
      ∀ (w : Fin n → ℝ) (b : ℝ),
        (∑ i, w i • axialOperator (calculus n) V l t i (J f)) = b • J f → (∑ i, w i * μ i) = b := by
  obtain ⟨μ,g,hg,he,hr⟩ := joint_levels_of_relations T hs hc hf
  refine ⟨μ, ?_, ?_⟩
  · intro i
    apply discriminant_of_axial_eigenfunction hP i l V (v i) (hv i) (hp i) (hV i) (J g)
      (fun h => hg (hJ (h.trans J.map_zero.symm))) (hphase g i)
    rw [← hax, he, map_smul, Algebra.smul_def]
  · intro w b h
    apply hr w b
    apply hJ
    simpa only [map_sum, map_smul, hax] using h


section Physical
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 150000
open scoped ContDiff
variable {m : ℕ}

private theorem face_conjugate_mul {T : ℝ} {ρ : Vector (m + 1) ℂ} {f g : A (m + 1)} {i : Fin (m + 1)}
    (hρ : star (ρ i) * ρ i = 1) (hf : FaceMultiplier T ρ f)
    (hg : FaceMultiplier T ρ g) (y : Fin m → ℝ) :
    (conjugate f * g).val (i.insertNth T y) = (conjugate f * g).val (i.insertNth 0 y) := by
  change star (f.val (i.insertNth T y)) * g.val (i.insertNth T y) =
    star (f.val (i.insertNth 0 y)) * g.val (i.insertNth 0 y)
  rw [hf i y, hg i y, star_mul]
  calc
    _ = (star (ρ i) * ρ i) * (star (f.val (i.insertNth 0 y)) * g.val (i.insertNth 0 y)) := by ring
    _ = _ := by rw [hρ, one_mul]

/-- Green's identity for a smooth axial operator with a real potential and
common unitary Bloch phases on the fields and their first axial derivatives. -/
theorem axialOperator_cellIntegral_symmetric {T : ℝ} (hT : 0 ≤ T) {ρ : Vector (m + 1) ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) (V : Vector (m + 1) (A (m + 1))) (l : Vector (m + 1) ℝ) (t : ℝ)
    (i : Fin (m + 1)) (u v : A (m + 1)) (hV : ∀ x, star ((V i).val x) = (V i).val x)
    (hu : FaceMultiplier T ρ u) (hv : FaceMultiplier T ρ v)
    (hdu : FaceMultiplier T ρ (partialDer i u)) (hdv : FaceMultiplier T ρ (partialDer i v)) :
    cellIntegral T (conjugate (axialOperator (calculus (m + 1)) V l t i u) * v) =
      cellIntegral T (conjugate u * axialOperator (calculus (m + 1)) V l t i v) := by
  classical
  let flux : A (m + 1) := conjugate u * partialDer i v - conjugate (partialDer i u) * v
  let W : Vector (m + 1) (A (m + 1)) := fun j => if j = i then flux else 0
  have hface (j : Fin (m + 1)) (y : Fin m → ℝ) :
      (W j).val (j.insertNth T y) = (W j).val (j.insertNth 0 y) := by
    by_cases h : j = i
    · subst j
      rw [show W i = flux by simp [W]]
      change (conjugate u * partialDer i v).val (i.insertNth T y) -
          (conjugate (partialDer i u) * v).val (i.insertNth T y) =
        (conjugate u * partialDer i v).val (i.insertNth 0 y) -
          (conjugate (partialDer i u) * v).val (i.insertNth 0 y)
      rw [face_conjugate_mul (hρ i) hu hdv y, face_conjugate_mul (hρ i) hdu hv y]
    · simp [W, h]
  have hdiv : div (calculus (m + 1)) W = partialDer i flux := by
    change (∑ j, partialDer j (if j = i then flux else 0 : A (m + 1))) = _
    simp only [apply_ite (partialDer _ : A (m + 1) → A (m + 1)), map_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have hz : cellIntegral T (partialDer i flux) = 0 := by
    have h := integral_div_zero T hT W hface
    rw [hdiv] at h
    exact h
  have hflux : partialDer i flux = conjugate u * partialDer i (partialDer i v) -
      conjugate (partialDer i (partialDer i u)) * v := by
    simp only [flux, map_sub, Derivation.leibniz, smul_eq_mul, partial_conjugate]
    ring
  have heq : conjugate (axialOperator (calculus (m + 1)) V l t i u) * v -
      conjugate u * axialOperator (calculus (m + 1)) V l t i v = partialDer i flux := by
    rw [hflux]
    apply Subtype.ext
    funext x
    change star (-((partialDer i (partialDer i u)).val x) -
        ((t - l i : ℝ) : ℂ) * (V i).val x * u.val x) * v.val x -
      star (u.val x) * (-((partialDer i (partialDer i v)).val x) -
        ((t - l i : ℝ) : ℂ) * (V i).val x * v.val x) =
      star (u.val x) * (partialDer i (partialDer i v)).val x -
        star ((partialDer i (partialDer i u)).val x) * v.val x
    have hr : star (((t - l i : ℝ) : ℂ)) = ((t - l i : ℝ) : ℂ) := Complex.conj_ofReal _
    simp only [star_sub, star_neg, star_mul, hr, hV]
    ring
  apply sub_eq_zero.mp
  rw [← map_sub, heq, hz]



/-- The unitary multipliers specified by the physical face phases. -/
def axialCharacter (θ : Vector n ℝ) : Vector n ℂ :=
  fun i => Complex.exp ((θ i : ℂ) * Complex.I)

theorem axialCharacter_unit (θ : Vector n ℝ) (i : Fin n) :
    star (axialCharacter θ i) * axialCharacter θ i = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    axialCharacter, Complex.norm_exp_ofReal_mul_I]
  norm_num

abbrev scalarBlochEnergySpace (P : ℝ) (θ : Vector n ℝ) (V : Vector n (A n))
    (l : Vector n ℝ) (t b : ℝ) :=
  axialEnergySpace (calculus n) V l t b (blochSpace P (axialCharacter θ))

/-- A smooth coordinate-periodic potential preserves the Bloch domain. -/
theorem axialMap_mem_blochSpace {P : ℝ} {ρ : Vector n ℂ} (V : Vector n (A n))
    (l : Vector n ℝ) (t : ℝ) (v : Fin n → ℝ → ℝ)
    (hp : ∀ i, Function.Periodic (v i) P)
    (hV : ∀ i x, (V i).val x = (v i (x i) : ℂ))
    (i : Fin n) (g : A n) (hg : g ∈ blochSpace P ρ) :
    axialMap (calculus n) V l t i g ∈ blochSpace P ρ := by
  have hper : V i ∈ blochSpace P 1 := by
    intro j x
    rw [hV i (x + P • dir j), hV i x, Pi.one_apply, one_mul]
    by_cases hij : i = j
    · subst j
      simpa [dir] using congrArg Complex.ofReal (hp i (x i))
    · have h : (x + P • dir j) i = x i := by
        simp [dir, Pi.single_eq_of_ne hij]
      rw [h]
  change -partialDer i (partialDer i g) - c (t - l i) * V i * g ∈ blochSpace P ρ
  rw [mul_assoc, ← Algebra.smul_def]
  exact (blochSpace P ρ).sub_mem
    ((blochSpace P ρ).neg_mem (partialDer_mem_blochSpace (partialDer_mem_blochSpace hg i) i))
    ((blochSpace P ρ).smul_mem _ (mul_mem_blochSpace hper hg))

private def axialInnerCore {S H : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : S →ₗ[ℝ] H) (hM : Function.Injective M) : InnerProductSpace.Core ℝ S where
  inner x y := inner ℝ (M x) (M y)
  conj_inner_symm x y := inner_conj_symm (M x) (M y)
  re_inner_nonneg x := real_inner_self_nonneg
  add_left x y z := by rw [map_add, inner_add_left]
  smul_left x y r := by rw [map_smul, inner_smul_left]
  definite x h := hM ((inner_self_eq_zero.mp h).trans M.map_zero.symm)

private theorem joint_levels_of_cellPairing {S H : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ S]
    (M : S →ₗ[ℝ] H) (hM : Function.Injective M)
    (D : Fin n → S →ₗ[ℝ] S)
    (hs : ∀ i x y, inner ℝ (M (D i x)) (M y) = inner ℝ (M x) (M (D i y)))
    (hc : Pairwise (Commute on D)) {f : S} (hf : f ≠ 0) :
    ∃ (μ : Fin n → ℝ) (g : S), g ≠ 0 ∧ (∀ i, D i g = μ i • g) ∧
      ∀ (w : Fin n → ℝ) (b : ℝ), (∑ i, w i • D i f) = b • f → (∑ i, w i * μ i) = b := by
  letI core : InnerProductSpace.Core ℝ S := axialInnerCore M hM
  letI : NormedAddCommGroup S := @InnerProductSpace.Core.toNormedAddCommGroup ℝ S _ _ _ core
  letI : InnerProductSpace ℝ S :=
    InnerProductSpace.ofCore (inferInstanceAs (PreInnerProductSpace.Core ℝ S))
  have hsym (i : Fin n) : (D i).IsSymmetric := fun x y => hs i x y
  exact joint_levels_of_relations D hsym hc hf

/-- Actual Hill roots for a nonzero smooth Bloch scalar solution, preserving all
linear axial identities. Finite dimensionality is the remaining scalar cutoff input. -/
theorem hill_levels_of_scalar_bloch {P t b : ℝ} (hP : 0 < P)
    (θ l : Vector (m + 1) ℝ) (V : Vector (m + 1) (A (m + 1)))
    (ha : Axial (calculus (m + 1)) V) (v : Fin (m + 1) → ℝ → ℝ)
    (hv : ∀ i, Continuous (v i)) (hp : ∀ i, Function.Periodic (v i) P)
    (hV : ∀ i x, (V i).val x = (v i (x i) : ℂ))
    [FiniteDimensional ℝ (scalarBlochEnergySpace P θ V l t b)]
    (f : A (m + 1)) (hf : f ≠ 0) (hphase : f ∈ blochSpace P (axialCharacter θ))
    (hE : (∑ i, axialOperator (calculus (m + 1)) V l t i f) = b • f) :
    ∃ μ : Vector (m + 1) ℝ,
      (∀ i, Hill.discriminant (q := fun s => -(t - l i) * v i s - μ i)
        (by fun_prop (disch := exact hv _)) hP (fun s => by simp only [hp i s]) =
        2 * Real.cos (θ i)) ∧
      ∀ (w : Vector (m + 1) ℝ) (a : ℝ),
        (∑ i, w i • axialOperator (calculus (m + 1)) V l t i f) = a • f →
          (∑ i, w i * μ i) = a := by
  classical
  let U := blochSpace P (axialCharacter θ)
  let S := scalarBlochEnergySpace P θ V l t b
  let fS : S := ⟨f, mem_axialEnergySpace.mpr ⟨hphase, hE⟩⟩
  have incl : S ≤ U := inf_le_left
  let M := subspaceCellL2 incl
  have hinj : Function.Injective M := subspaceCellL2_injective hP (axialCharacter_unit θ) incl
  have hU (i : Fin (m + 1)) (g : A (m + 1)) (hg : g ∈ U) :
      axialMap (calculus (m + 1)) V l t i g ∈ U :=
    axialMap_mem_blochSpace V l t v hp hV i g hg
  let D (i : Fin (m + 1)) : S →ₗ[ℝ] S :=
    (axialMap (calculus (m + 1)) V l t i).restrict fun _ hg =>
      axialMap_mem_energySpace (calculus (m + 1)) V ha l t b U hU hg i
  have hid (x y : S) : inner ℝ (M x) (M y) =
      (cellIntegral P (conjugate x.val * y.val)).re :=
    inner_subspaceCellL2 incl x y
  have hs (i : Fin (m + 1)) (x y : S) :
      inner ℝ (M (D i x)) (M y) = inner ℝ (M x) (M (D i y)) := by
    rw [hid (D i x) y, hid x (D i y)]
    have hx : x.val ∈ U := x.property.1
    have hy : y.val ∈ U := y.property.1
    exact congrArg Complex.re (axialOperator_cellIntegral_symmetric hP.le
      (axialCharacter_unit θ) V l t i x.val y.val (fun x => by rw [hV]; exact Complex.conj_ofReal _)
      (faceMultiplier_of_mem_blochSpace hx) (faceMultiplier_of_mem_blochSpace hy)
      (faceMultiplier_of_mem_blochSpace (partialDer_mem_blochSpace hx i))
      (faceMultiplier_of_mem_blochSpace (partialDer_mem_blochSpace hy i)))
  have hc : Pairwise (Commute on D) := by
    intro i j _
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (axialMap_commute (calculus (m + 1)) V ha l t i j).eq x.val
  have hg : fS ≠ 0 := fun h => hf (congrArg Subtype.val h)
  obtain ⟨μ, g, hgne, heig, hrelations⟩ := joint_levels_of_cellPairing M hinj D hs hc hg
  have hg0 : g.val ≠ 0 := fun h => hgne (Subtype.ext h)
  refine ⟨μ, ?_, ?_⟩
  · intro i
    apply discriminant_of_axial_eigenfunction hP i l V (v i) (hv i) (hp i) (hV i) g.val hg0
      (g.property.1 i)
    have h := congrArg (fun y : S => y.val) (heig i)
    exact h
  · intro w a h
    apply hrelations w a
    apply Subtype.val_injective
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h

/-- Hidden-symmetry eigencomponents yield actual Hill phases, the total energy, and
the branch-specific relation, with no exception at an exact pole. -/
theorem hill_admission_of_smooth_eigencomponents {P E t : ℝ} (hP : 0 < P)
    (θ l : Vector (m + 1) ℝ) (hl : Function.Injective l)
    (V : Vector (m + 1) (A (m + 1))) (ha : Axial (calculus (m + 1)) V)
    (v : Fin (m + 1) → ℝ → ℝ) (hv : ∀ i, Continuous (v i))
    (hp : ∀ i, Function.Periodic (v i) P)
    (hV : ∀ i x, (V i).val x = (v i (x i) : ℂ))
    [FiniteDimensional ℝ (scalarBlochEnergySpace P θ V l t E)]
    {F : Vector (m + 1) (A (m + 1))} {f : A (m + 1)}
    (hF : F ≠ 0) (hFphase : ∀ i, F i ∈ blochSpace P (axialCharacter θ))
    (hfphase : f ∈ blochSpace P (axialCharacter θ))
    (hMax : electricOperator (calculus (m + 1)) F = mulD (base E l V) (potentialSum V) l F)
    (heig : EigenComponents (calculus (m + 1)) l t F f)
    (hd : div (calculus (m + 1)) F = -(potentialSum V * f))
    (hdL : div (calculus (m + 1)) (diag l F) = base E l V * f) :
    ∃ μ : Vector (m + 1) ℝ,
      (∀ i, Hill.discriminant (q := fun s => -(t - l i) * v i s - μ i)
        (by fun_prop (disch := exact hv _)) hP (fun s => by simp only [hp i s]) =
        2 * Real.cos (θ i)) ∧ (∑ i, μ i) = E ∧ PoleRelation l μ t := by
  classical
  by_cases hreg : ∀ i, t ≠ l i
  · obtain ⟨hf, h₁, h₂⟩ := regular_scalar_equations (calculus (m + 1)) hreg hF heig hd hdL
    obtain ⟨μ, hμ, hw⟩ := hill_levels_of_scalar_bloch hP θ l V ha v hv hp hV f hf hfphase
      (by simpa only [Algebra.smul_def] using h₁)
    refine ⟨μ, hμ, ?_, Or.inl ⟨hreg, ?_⟩⟩
    · simpa only [one_mul] using hw (fun _ => 1) E (by simpa only [Algebra.smul_def, map_one, one_mul] using h₁)
    · simpa only [div_eq_inv_mul] using hw (fun i => (t - l i)⁻¹) 0
        (by simpa only [Algebra.smul_def, map_zero, zero_mul] using h₂)
  · push_neg at hreg
    obtain ⟨i, rfl⟩ := hreg
    obtain ⟨g, hgsrc, hg, hdm, h₁⟩ :=
      pole_scalar_equation_with_witness (calculus (m + 1)) i hl hF hMax heig hd hdL
    have hpg : g ∈ blochSpace P (axialCharacter θ) :=
      hgsrc.elim (fun h => h ▸ hfphase) (fun h => h ▸ hFphase i)
    have hdm' : partialDer i g = 0 := hdm
    have hzero : axialOperator (calculus (m + 1)) V l (l i) i g = 0 := by
      change -(partialDer i (partialDer i g)) - c (l i - l i) * V i * g = 0
      rw [hdm']
      simp
    have hsum := Finset.sum_erase_add (s := Finset.univ)
      (fun j => axialOperator (calculus (m + 1)) V l (l i) j g) (Finset.mem_univ i)
    simp only [hzero, add_zero, h₁, ← Algebra.smul_def] at hsum
    obtain ⟨μ, hμ, hw⟩ := hill_levels_of_scalar_bloch hP θ l V ha v hv hp hV g hg hpg hsum.symm
    refine ⟨μ, hμ, ?_, Or.inr ⟨i, rfl, ?_⟩⟩
    · simpa only [one_mul] using hw (fun _ => 1) E (by simpa only [one_smul] using hsum.symm)
    · simpa using hw (fun j => if i = j then 1 else 0) 0 (by simp [ite_smul, hzero])


open scoped BoundedContinuousFunction

/-- In the product-profile dielectric, the axial Hill coefficient uses the
same coupling convention as the native pole and regular covers. -/
theorem scaled_hill_admission_of_eigencomponents {P z t : ℝ} (hP : 0 < P)
    (θ : Vector (m + 1) ℝ) (W : ℝ →ᵇ ℝ) (hs : ContDiff ℝ ∞ (W : ℝ → ℝ))
    (hp : Function.Periodic W P)
    [FiniteDimensional ℝ (scalarBlochEnergySpace P θ (scaledProfile z W hs) principalAxes t z
      : Submodule ℝ (A (m + 1)))]
    {F : Vector (m + 1) (A (m + 1))} {f : A (m + 1)}
    (hF : F ≠ 0) (hFphase : ∀ i, F i ∈ blochSpace P (axialCharacter θ))
    (hfphase : f ∈ blochSpace P (axialCharacter θ))
    (hMax : electricOperator (calculus (m + 1)) F =
      mulD (base z principalAxes (scaledProfile z W hs)) (potentialSum (scaledProfile z W hs))
        principalAxes F)
    (heig : EigenComponents (calculus (m + 1)) principalAxes t F f)
    (hd : div (calculus (m + 1)) F = -(potentialSum (scaledProfile z W hs) * f))
    (hdL : div (calculus (m + 1)) (diag principalAxes F) =
      base z principalAxes (scaledProfile z W hs) * f) :
    ∃ μ : Vector (m + 1) ℝ,
      (∀ i, Hill.couplingDiscriminant W W.continuous hP hp
        (-(t - principalAxes i) * z, μ i) = 2 * Real.cos (θ i)) ∧
      (∑ i, μ i) = z ∧ PoleRelation principalAxes μ t := by
  let V : Vector (m + 1) (A (m + 1)) := scaledProfile z W hs
  have hev (i : Fin (m + 1)) (x : X (m + 1)) :
      (V i).val x = ((z * W (x i) : ℝ) : ℂ) := (Complex.ofReal_mul _ _).symm
  obtain ⟨μ, hμ, hsum, hrel⟩ := hill_admission_of_smooth_eigencomponents hP θ principalAxes
    principalAxes_injective V (scaledProfile_axial z W hs) (fun _ s => z * W s)
    (fun _ => continuous_const.mul W.continuous)
    (fun _ s => congrArg (z * ·) (hp s)) hev hF hFphase hfphase hMax heig hd hdL
  refine ⟨μ, ?_, hsum, hrel⟩
  intro i
  have hcoef : (fun s : ℝ => ((-(t - principalAxes i) * z) • W : ℝ →ᵇ ℝ) s - μ i) =
      (fun s => -(t - principalAxes i) * (z * W s) - μ i) := by
    funext s
    change (-(t - principalAxes i) * z) * W s - μ i = _
    ring
  have hsame {g₁ g₂ : ℝ → ℝ} (he : g₁ = g₂) (hc₁ : Continuous g₁) (hc₂ : Continuous g₂)
      (hp₁ : Function.Periodic g₁ P) (hp₂ : Function.Periodic g₂ P) :
      Hill.discriminant hc₁ hP hp₁ = Hill.discriminant hc₂ hP hp₂ := by
    subst g₂
    rfl
  unfold Hill.couplingDiscriminant
  exact (hsame hcoef _ _ _ _).trans (hμ i)

end Physical
end Smooth
end MaxwellND
