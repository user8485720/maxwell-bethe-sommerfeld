import MaxwellND.Separation

/-! Smooth global Bloch functions and the physical cell compression of the
separated electric Maxwell operator. -/

noncomputable section
namespace MaxwellND.Smooth

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

/-- Evaluation as a real algebra homomorphism on smooth cell functions. -/
def evalCell (x : X n) : A n →ₐ[ℝ] ℂ where
  toFun f := f.val x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem cell_sum_apply (x : X n) (W : Fin n → A n) :
    (∑ i, W i).val x = ∑ i, (W i).val x :=
  map_sum (evalCell x) W Finset.univ

/-- Smooth fields with prescribed global Floquet multipliers. -/
def blochSpace (T : ℝ) (ρ : Vector n ℂ) : Submodule ℝ (A n) where
  carrier := {g | ∀ i x, g.val (x + T • dir i) = ρ i * g.val x}
  zero_mem' := fun i x => (mul_zero _).symm
  add_mem' := by
    intro f g hf hg i x
    change f.val _ + g.val _ = ρ i * (f.val x + g.val x)
    rw [hf i x, hg i x, mul_add]
  smul_mem' := by
    intro r f hf i x
    change (r : ℂ) * f.val _ = ρ i * ((r : ℂ) * f.val x)
    rw [hf i x]
    ring

/-- All first derivatives inherit the global Bloch multipliers. -/
theorem partialDer_mem_blochSpace {T : ℝ} {ρ : Vector n ℂ} {g : (A n)}
    (hg : g ∈ blochSpace T ρ) (i : Fin n) : partialDer i g ∈ blochSpace T ρ := by
  intro j x
  have hfun : (fun y : (X n) => g.val (y + T • dir j)) = (fun y => ρ j * g.val y) :=
    funext (hg j)
  change (fderiv ℝ g.val (x + T • dir j)) (dir i) = ρ j * (fderiv ℝ g.val x) (dir i)
  simp only [← fderiv_comp_add_right (T • dir j), hfun, fderiv_const_mul (differentiable g x),
    ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem liftAxis_mem_periodic {T : ℝ} (j : Fin n) (v : ℝ → ℂ) (hv : ContDiff ℝ ∞ v)
    (hp : Function.Periodic v T) : liftAxis j v hv ∈ blochSpace T 1 := by
  intro i x
  change v ((x + T • dir i) j) = 1 * v (x j)
  by_cases e : j = i
  · subst i
    simpa [dir] using hp (x j)
  · simp [dir, Pi.single_eq_of_ne e]



def conjugate (f : (A n)) : (A n) :=
  ⟨fun x => star (f.val x), Complex.conjCLE.contDiff.comp (smooth f)⟩

theorem partial_conjugate (i : Fin n) (f : (A n)) :
    partialDer i (conjugate f) = conjugate (partialDer i f) := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (Complex.conjCLE ∘ f.val) x (dir i) = star (fderiv ℝ f.val x (dir i))
  rw [fderiv_comp x Complex.conjCLE.differentiableAt (differentiable f x), Complex.conjCLE.fderiv]
  rfl



def cellIntegral (T : ℝ) : (A n) →ₗ[ℝ] ℂ where
  toFun f := ∫ x in Set.Icc (0 : (X n)) (fun _ => T), f.val x
  map_add' f g := integral_add ((smooth f).continuous.continuousOn.integrableOn_compact isCompact_Icc)
    ((smooth g).continuous.continuousOn.integrableOn_compact isCompact_Icc)
  map_smul' r f := integral_smul r f.val

def energyForm (T : ℝ) (w : Vector n (A n)) (i : Fin n) (F G : Vector n (A n)) : ℝ :=
  (cellIntegral T (conjugate (F i) * (w i * G i))).re

theorem energyForm_symmetric {T : ℝ} (w : Vector n (A n)) (hreal : ∀ i x, star ((w i).val x) = (w i).val x)
    (i : Fin n) (F G : Vector n (A n)) : energyForm T w i F G = energyForm T w i G F := by
  have hc : ∀ a : (A n), cellIntegral T (conjugate a) = star (cellIntegral T a) := by
    intro a
    exact integral_conj
  have hv : conjugate (conjugate (F i) * (w i * G i)) = conjugate (G i) * (w i * F i) := by
    apply Subtype.ext
    funext x
    change star (star ((F i).val x) * ((w i).val x * (G i).val x)) = _
    simp only [star_mul, star_star, hreal]
    change (star ((G i).val x) * (w i).val x) * (F i).val x =
      star ((G i).val x) * ((w i).val x * (F i).val x)
    ring
  rw [energyForm, energyForm, ← hv, hc]
  rfl

theorem energyForm_nonneg {T : ℝ} (w : Vector n (A n))
    (hpos : ∀ i x, 0 ≤ ((w i).val x).re) (i : Fin n) (F : Vector n (A n)) :
    0 ≤ energyForm T w i F F := by
  let a := conjugate (F i) * (w i * F i)
  have hint := (smooth a).continuous.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_Icc : IsCompact (Set.Icc (0 : (X n)) (fun _ => T)))
  change 0 ≤ RCLike.re (∫ x in Set.Icc (0 : (X n)) (fun _ => T), a.val x)
  rw [← integral_re hint]
  apply integral_nonneg
  intro x
  change 0 ≤ (star ((F i).val x) * ((w i).val x * (F i).val x)).re
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_nonneg (hpos i x) (sq_nonneg ((F i).val x).re),
    mul_nonneg (hpos i x) (sq_nonneg ((F i).val x).im)]



def latticeVector (T : ℝ) (m : Fin n → ℤ) : (X n) := fun i => T * (m i : ℝ)

def cellIndex (T : ℝ) (x : (X n)) : (Fin n → ℤ) := fun i => ⌊x i / T⌋

/-- The translate of the basic cell by `-T n`, matching the sample convention. -/
def cellAt (T : ℝ) (m : (Fin n → ℤ)) : Set (X n) := {x | cellIndex T x = -m}

theorem mem_cell_zero_iff {T : ℝ} (hT : 0 < T) (x : (X n)) :
    x ∈ cellAt T 0 ↔ ∀ i, 0 ≤ x i ∧ x i < T := by
  simp only [cellAt, Set.mem_setOf_eq, neg_zero, funext_iff, cellIndex, Pi.zero_apply,
    Int.floor_eq_zero_iff, Set.mem_Ico, le_div_iff₀ hT, div_lt_iff₀ hT, zero_mul, one_mul]

theorem cellIndex_sub {T : ℝ} (hT : T ≠ 0) (x : (X n)) (m : (Fin n → ℤ)) :
    cellIndex T (x - latticeVector T m) = cellIndex T x - m := by
  funext i
  dsimp [cellIndex, latticeVector]
  have h : (x i - T * (m i : ℝ)) / T = x i / T - (m i : ℝ) := by field_simp
  rw [h, Int.floor_sub_intCast]

/-- Complex-valued square-integrable functions for the physical volume of the cell.
Its real Hilbert pairing integrates the real part of the complex scalar product. -/
abbrev PhysicalCellL2 (n : ℕ) (P : ℝ) := Lp ℂ 2 (volume.restrict (Icc (0 : (X n)) (fun _ => P)))

private theorem smooth_memLp (P : ℝ) (f : (A n)) :
    MemLp f.val 2 (volume.restrict (Icc (0 : (X n)) (fun _ => P))) := by
  have hcompact : IsCompact (Icc (0 : (X n)) (fun _ => P)) := isCompact_Icc
  letI : IsFiniteMeasure (volume.restrict (Icc (0 : (X n)) (fun _ => P))) :=
    isFiniteMeasure_restrict.mpr (hcompact.measure_lt_top (μ := volume)).ne
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn (smooth f).continuous.continuousOn
  exact (memLp_const C).mono (smooth f).continuous.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx =>
      (hC x hx).trans (le_abs_self C))

/-- Restrict a smooth function to physical cell volume as an `L²` class. -/
def smoothCellL2 (P : ℝ) : (A n) →ₗ[ℝ] PhysicalCellL2 n P where
  toFun f := (smooth_memLp P f).toLp f.val
  map_add' f g := (smooth_memLp P f).toLp_add (smooth_memLp P g)
  map_smul' _ _ := rfl

/-- The real `L²` pairing is the real part of the smooth cell integral. -/
theorem inner_smoothCellL2 (P : ℝ) (f g : (A n)) :
    inner ℝ (smoothCellL2 P f) (smoothCellL2 P g) =
      (cellIntegral P (conjugate f * g)).re := by
  rw [L2.inner_def]
  let S := Icc (0 : (X n)) (fun _ => P)
  have hint : Integrable (conjugate f * g).val (volume.restrict S) :=
    (smooth (conjugate f * g)).continuous.continuousOn.integrableOn_compact isCompact_Icc
  calc
    _ = ∫ x in S, ((conjugate f * g).val x).re := by
      apply integral_congr_ae
      filter_upwards [(smooth_memLp P f).coeFn_toLp, (smooth_memLp P g).coeFn_toLp] with x hf hg
      change inner ℝ ((smooth_memLp P f).toLp f.val x) ((smooth_memLp P g).toLp g.val x) = _
      rw [hf, hg, Complex.inner]
      change (g.val x * star (f.val x)).re = (star (f.val x) * g.val x).re
      rw [mul_comm]
    _ = _ := integral_re hint

private theorem cell_subset_closure_interior {P : ℝ} (hP : 0 < P) :
    Icc (0 : (X n)) (fun _ => P) ⊆ closure (interior (Icc (0 : (X n)) (fun _ => P))) := by
  let U : Set (X n) := univ.pi (fun _ : Fin n => Ioo (0 : ℝ) P)
  have hUo : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hUi : U ⊆ Icc (0 : (X n)) (fun _ => P) := by
    intro x hx
    exact ⟨fun i => (mem_pi.mp hx i (mem_univ _)).1.le,
      fun i => (mem_pi.mp hx i (mem_univ _)).2.le⟩
  have hcl : Icc (0 : (X n)) (fun _ => P) ⊆ closure U := by
    change Icc (0 : (X n)) (fun _ => P) ⊆ closure (univ.pi (fun _ : Fin n => Ioo (0 : ℝ) P))
    rw [closure_pi_set]
    intro x hx
    apply mem_pi.mpr
    intro i _
    rw [closure_Ioo hP.ne]
    exact ⟨hx.1 i, hx.2 i⟩
  exact hcl.trans (closure_mono (interior_maximal hUi hUo))

private theorem bloch_norm_periodic_lattice {P : ℝ} {ρ : Vector n ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) {f : (A n)} (hf : f ∈ blochSpace P ρ)
    (m : (Fin n → ℤ)) :
    Function.Periodic (fun x => ‖f.val x‖) (latticeVector P m) := by
  classical
  have hunit (i : Fin n) : ‖ρ i‖ = 1 := by
    have e := congrArg (fun w : ℂ => ‖w‖) (hρ i)
    simp only [norm_mul, norm_star, norm_one] at e
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [pow_two, mul_one] using e)
  have haxis (i : Fin n) : Function.Periodic (fun x => ‖f.val x‖) (P • dir i) := by
    intro x
    change ‖f.val (x + P • dir i)‖ = ‖f.val x‖
    rw [hf i x, norm_mul, hunit, one_mul]
  have hfin (s : Finset (Fin n)) :
      Function.Periodic (fun x => ‖f.val x‖) (∑ i ∈ s, m i • (P • dir i)) := by
    induction s using Finset.induction_on with
    | empty => simp [Function.Periodic]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ((haxis i).zsmul (m i)).add_period ih
  have he : latticeVector P m = ∑ i : Fin n, m i • (P • dir i) := by
    funext j
    simp [latticeVector, dir, Finset.sum_apply, Pi.single_apply, zsmul_eq_mul, mul_ite,
      mul_comm]
  rw [he]
  exact hfin Finset.univ

/-- The real-linear cell restriction of smooth functions with prescribed Bloch phases. -/
def blochCellL2 (P : ℝ) (ρ : Vector n ℂ) : blochSpace P ρ →ₗ[ℝ] PhysicalCellL2 n P :=
  (smoothCellL2 P).comp (blochSpace P ρ).subtype

/-- A smooth Bloch field is determined by its `L²` class on one cell. -/
theorem blochCellL2_injective {P : ℝ} (hP : 0 < P) {ρ : Vector n ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) : Function.Injective (blochCellL2 P ρ) := by
  suffices hzero : ∀ f : blochSpace P ρ, blochCellL2 P ρ f = 0 → f = 0 by
    intro f g hfg
    let d : blochSpace P ρ := ⟨f.val - g.val, (blochSpace P ρ).sub_mem f.property g.property⟩
    have hd : blochCellL2 P ρ d = 0 := by
      change smoothCellL2 P (f.val - g.val) = 0
      change smoothCellL2 P f.val = smoothCellL2 P g.val at hfg
      rw [map_sub, hfg, sub_self]
    apply Subtype.ext
    apply Subtype.ext
    funext x
    have e := congrArg (fun u : blochSpace P ρ => u.val.val x) (hzero d hd)
    exact sub_eq_zero.mp (show f.val.val x - g.val.val x = 0 from e)
  intro f hf
  have hAE : (f.val : (A n)).val =ᵐ[volume.restrict (Icc (0 : (X n)) (fun _ => P))] (0 : (X n) → ℂ) := by
    change (smooth_memLp P f.val).toLp f.val.val = 0 at hf
    rw [← (smooth_memLp P (0 : (A n))).toLp_zero] at hf
    exact (MemLp.toLp_eq_toLp_iff _ _).mp hf
  have hcell := Measure.eqOn_of_ae_eq hAE (smooth f.val).continuous.continuousOn
    continuous_zero.continuousOn (cell_subset_closure_interior hP)
  apply Subtype.ext
  apply Subtype.ext
  funext x
  let m := cellIndex P x
  let y := x - latticeVector P m
  have hzero : y ∈ cellAt P 0 := by
    change cellIndex P (x - latticeVector P m) = -(0 : (Fin n → ℤ))
    rw [cellIndex_sub hP.ne']
    simp [m]
  have hy := (mem_cell_zero_iff hP y).mp hzero
  have hfy : f.val.val y = 0 := hcell ⟨fun i => (hy i).1, fun i => (hy i).2.le⟩
  have hper := bloch_norm_periodic_lattice hρ f.property m y
  change ‖f.val.val (y + latticeVector P m)‖ = ‖f.val.val y‖ at hper
  have hxy : y + latticeVector P m = x := sub_add_cancel _ _
  rw [hxy, hfy, norm_zero] at hper
  exact norm_eq_zero.mp hper

/-- Restrict any smooth subspace contained in the prescribed Bloch space to cell volume. -/
def subspaceCellL2 {P : ℝ} {ρ : Vector n ℂ} {U : Submodule ℝ (A n)}
    (hU : U ≤ blochSpace P ρ) : U →ₗ[ℝ] PhysicalCellL2 n P :=
  (blochCellL2 P ρ).comp (Submodule.inclusion hU)

theorem subspaceCellL2_injective {P : ℝ} (hP : 0 < P) {ρ : Vector n ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) {U : Submodule ℝ (A n)} (hU : U ≤ blochSpace P ρ) :
    Function.Injective (subspaceCellL2 hU) := by
  intro f g h
  exact Subtype.ext (congrArg (fun a : blochSpace P ρ => a.val) (blochCellL2_injective hP hρ h))

theorem inner_subspaceCellL2 {P : ℝ} {ρ : Vector n ℂ} {U : Submodule ℝ (A n)}
    (hU : U ≤ blochSpace P ρ) (f g : U) :
    inner ℝ (subspaceCellL2 hU f) (subspaceCellL2 hU g) =
      (cellIntegral P (conjugate f.val * g.val)).re :=
  inner_smoothCellL2 P f.val g.val

private def weightRoot (w : (A n)) (hw : ∀ x, 0 < (w.val x).re) : (A n) :=
  ⟨fun x => ((Real.sqrt (w.val x).re : ℝ) : ℂ), Complex.ofRealCLM.contDiff.comp
    ((Complex.reCLM.contDiff.comp (smooth w)).sqrt fun x => (hw x).ne')⟩

private theorem weightRoot_bloch {P : ℝ} {ρ : Vector n ℂ} {g w : (A n)} (hw : ∀ x, 0 < (w.val x).re)
    (hp : w ∈ blochSpace P 1) (hg : g ∈ blochSpace P ρ) :
    weightRoot w hw * g ∈ blochSpace P ρ := by
  intro i x
  change (Real.sqrt (w.val (x + P • dir i)).re : ℂ) * g.val (x + P • dir i) =
    ρ i * ((Real.sqrt (w.val x).re : ℂ) * g.val x)
  simp only [hp i x, Pi.one_apply, one_mul, hg i x]
  ring

/-- Multiplication by the componentwise positive square root embeds the weighted
physical inner product into the product of the coordinate cell L² spaces. -/
theorem exists_weightedCellEmbedding {P : ℝ} (hP : 0 < P) {ρ : Vector n ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) (w : Vector n (A n))
    (hreal : ∀ i x, star ((w i).val x) = (w i).val x)
    (hpos : ∀ i x, 0 < ((w i).val x).re) (hp : ∀ i, w i ∈ blochSpace P 1)
    (U : Submodule ℝ (Vector n (A n))) (hU : ∀ f ∈ U, ∀ i, f i ∈ blochSpace P ρ) :
    ∃ J : U →ₗ[ℝ] PiLp 2 (fun _ : Fin n => PhysicalCellL2 n P), Function.Injective J ∧
      ∀ f g : U, inner ℝ (J f) (J g) = ∑ i, energyForm P w i f.val g.val := by
  let a (i : Fin n) := weightRoot (w i) (hpos i)
  let W (f : U) (i : Fin n) := a i * f.val i
  let J : U →ₗ[ℝ] PiLp 2 (fun _ : Fin n => PhysicalCellL2 n P) :=
    { toFun := fun f => WithLp.toLp 2 (fun i => smoothCellL2 P (W f i))
      map_add' := fun f g => PiLp.ext fun i => by
        change smoothCellL2 P (a i * (f.val i + g.val i)) = _
        rw [mul_add, map_add]
        rfl
      map_smul' := fun r f => PiLp.ext fun i => by
        change smoothCellL2 P (a i * (r • f.val i)) = _
        rw [mul_smul_comm, map_smul]
        rfl }
  have hW (f : U) (i : Fin n) : W f i ∈ blochSpace P ρ :=
    weightRoot_bloch (hpos i) (hp i) (hU _ f.property i)
  refine ⟨J, ?_, ?_⟩
  · intro f g h
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext x
    have h' := congrArg (fun v : PiLp 2 (fun _ : Fin n => PhysicalCellL2 n P) => v i) h
    have hh := blochCellL2_injective hP hρ
      (a₁ := ⟨W f i, hW f i⟩) (a₂ := ⟨W g i, hW g i⟩) h'
    have hx := congrArg (fun v : blochSpace P ρ => v.val.val x) hh
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hpos i x)).ne') hx
  · intro f g
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℝ (smoothCellL2 P (W f i)) (smoothCellL2 P (W g i)) = _
    rw [inner_smoothCellL2, energyForm]
    congr 2
    apply Subtype.ext
    funext x
    change star (((Real.sqrt ((w i).val x).re : ℝ) : ℂ) * (f.val i).val x) *
      (((Real.sqrt ((w i).val x).re : ℝ) : ℂ) * (g.val i).val x) =
      star ((f.val i).val x) * ((w i).val x * (g.val i).val x)
    have hr := (Complex.conj_eq_iff_re.mp (hreal i x))
    have hsq : (((Real.sqrt ((w i).val x).re : ℝ) : ℂ))^2 = (w i).val x := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hpos i x).le, hr]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    linear_combination ((starRingEnd ℂ) ((f.val i).val x) * (g.val i).val x) * hsq

/-- Smooth vector fields with the prescribed multipliers solving the electric Maxwell equation. -/
def maxwellSolutionSpace (T : ℝ) (ρ : Vector n ℂ) (B C : (A n)) (l : Vector n ℝ) :
    Submodule ℝ (Vector n (A n)) where
  carrier := {F | (∀ i, F i ∈ blochSpace T ρ) ∧ electricOperator (calculus n) F = mulD B C l F}
  zero_mem' := by
    constructor
    · intro i
      exact (blochSpace T ρ).zero_mem
    · funext i
      simp [electricOperator_components, div, lap, mulD]
  add_mem' := by
    intro F G hF hG
    change (∀ i, (F + G) i ∈ blochSpace T ρ) ∧
      electricOperator (calculus n) (F + G) = mulD B C l (F + G)
    refine ⟨fun i => (blochSpace T ρ).add_mem (hF.1 i) (hG.1 i), ?_⟩
    rw [electricOperator_add, hF.2, hG.2]
    funext i
    simp [mulD, mul_add]
  smul_mem' := by
    intro r F hF
    change (∀ i, (r • F) i ∈ blochSpace T ρ) ∧
      electricOperator (calculus n) (r • F) = mulD B C l (r • F)
    refine ⟨fun i => (blochSpace T ρ).smul_mem r (hF.1 i), ?_⟩
    funext i
    have he : electricOperator (calculus n) (r • F) i = r • electricOperator (calculus n) F i := by
      simp only [electricOperator_components, div, lap, Pi.smul_apply, Derivation.map_smul,
        ← Finset.smul_sum, smul_sub]
    rw [he, hF.2]
    simp [mulD, Algebra.smul_def]
    ring

@[simp] theorem mem_maxwellSolutionSpace {T : ℝ} {ρ : Vector n ℂ} {B C : (A n)} {l : Vector n ℝ}
    {F : Vector n (A n)} :
    F ∈ maxwellSolutionSpace T ρ B C l ↔
      (∀ i, F i ∈ blochSpace T ρ) ∧ electricOperator (calculus n) F = mulD B C l F :=
  Iff.rfl

theorem mul_mem_blochSpace {T : ℝ} {ρ : Vector n ℂ} {b f : (A n)}
    (hb : b ∈ blochSpace T 1) (hf : f ∈ blochSpace T ρ) : b * f ∈ blochSpace T ρ := by
  intro i x
  change b.val _ * f.val _ = ρ i * (b.val x * f.val x)
  rw [hb i x, hf i x]
  simp only [Pi.one_apply, one_mul]
  ring

private theorem inv_unit_mem_blochSpace {T : ℝ} {B : (A n)ˣ}
    (hB : (↑B : (A n)) ∈ blochSpace T 1) : (↑B⁻¹ : (A n)) ∈ blochSpace T 1 := by
  intro i x
  have hm (y : (X n)) : ((↑B⁻¹ : (A n)).val y) * (↑B : (A n)).val y = 1 :=
    congrArg (fun f : (A n) => f.val y) B.inv_mul
  have hn : (↑B : (A n)).val x ≠ 0 := by
    intro h
    simpa only [h, mul_zero, zero_ne_one] using hm x
  have hb : (↑B : (A n)).val (x + T • dir i) = (↑B : (A n)).val x := by
    simpa only [Pi.one_apply, one_mul] using hB i x
  simp only [Pi.one_apply, one_mul]
  apply mul_right_cancel₀ hn
  rw [← hb, hm]
  rw [hb, hm]

private theorem diag_mem_blochSpace {T : ℝ} {ρ : Vector n ℂ} {F : Vector n (A n)}
    (hF : ∀ i, F i ∈ blochSpace T ρ) (l : Vector n ℝ) (i : Fin n) :
    diag l F i ∈ blochSpace T ρ := by
  simpa only [diag, ← Algebra.smul_def] using (blochSpace T ρ).smul_mem (l i) (hF i)

private theorem div_mem_blochSpace {T : ℝ} {ρ : Vector n ℂ} {F : Vector n (A n)}
    (hF : ∀ i, F i ∈ blochSpace T ρ) : div (calculus n) F ∈ blochSpace T ρ :=
  (blochSpace T ρ).sum_mem fun i _ => partialDer_mem_blochSpace (hF i) i

/-- The unique divergence potential obtained by division by the unit dielectric base. -/
def divergencePotential (B : (A n)ˣ) (l : Vector n ℝ) (F : Vector n (A n)) : (A n) :=
  (↑B⁻¹ : (A n)) * div (calculus n) (diag l F)

theorem divergencePotential_mem {T : ℝ} {ρ : Vector n ℂ} {B : (A n)ˣ} {l : Vector n ℝ}
    {F : Vector n (A n)} (hB : (↑B : (A n)) ∈ blochSpace T 1) (hF : ∀ i, F i ∈ blochSpace T ρ) :
    divergencePotential B l F ∈ blochSpace T ρ :=
  mul_mem_blochSpace (inv_unit_mem_blochSpace hB)
    (div_mem_blochSpace (diag_mem_blochSpace hF l))

theorem divergencePotential_identities {B : (A n)ˣ} {C : (A n)} {l : Vector n ℝ} {F : Vector n (A n)}
    (hax : ∀ i, (calculus n).partialD i (↑B : (A n)) + c (l i) * (calculus n).partialD i C = 0)
    (hF : electricOperator (calculus n) F = mulD (↑B : (A n)) C l F) :
    div (calculus n) F = -(C * divergencePotential B l F) ∧
      div (calculus n) (diag l F) = (↑B : (A n)) * divergencePotential B l F := by
  obtain ⟨f, hf, hLf⟩ := exists_divergence_potential (calculus n) B.isUnit hax hF
  have he : divergencePotential B l F = f := by
    rw [divergencePotential, hLf, ← mul_assoc, Units.inv_mul, one_mul]
  rw [he]
  exact ⟨hf, hLf⟩

private def hiddenLinear (B : (A n)ˣ) (l : Vector n ℝ) : Vector n (A n) →ₗ[ℝ] Vector n (A n) where
  toFun F := diag l F + grad (calculus n) (divergencePotential B l F)
  map_add' F G := by
    funext i
    simp only [Pi.add_apply, diag, grad, divergencePotential, div, mul_add, map_add,
      Finset.sum_add_distrib]
    abel
  map_smul' r F := by
    funext i
    have hdiag : diag l (r • F) = r • diag l F := by
      funext j
      simp only [diag, Pi.smul_apply, Algebra.smul_def]
      ac_rfl
    have hdiv : div (calculus n) (r • diag l F) = r • div (calculus n) (diag l F) := by
      simp only [div, Pi.smul_apply, Derivation.map_smul, Finset.smul_sum]
    have hpot : divergencePotential B l (r • F) = r • divergencePotential B l F := by
      rw [divergencePotential, hdiag, hdiv, divergencePotential]
      simp only [Algebra.smul_def]
      ac_rfl
    simp only [Pi.add_apply, hdiag, grad, hpot, Derivation.map_smul, RingHom.id_apply,
      Pi.smul_apply, smul_add]

/-- Hidden symmetry as an endomorphism of the actual smooth vector Maxwell solution space. -/
def hiddenSymmetryMap {T : ℝ} {ρ : Vector n ℂ} (B : (A n)ˣ) (C : (A n)) (l : Vector n ℝ)
    (hB : (↑B : (A n)) ∈ blochSpace T 1)
    (hax : ∀ i, (calculus n).partialD i (↑B : (A n)) + c (l i) * (calculus n).partialD i C = 0) :
    maxwellSolutionSpace T ρ (↑B : (A n)) C l →ₗ[ℝ] maxwellSolutionSpace T ρ (↑B : (A n)) C l :=
  ((hiddenLinear B l).comp (maxwellSolutionSpace T ρ (↑B : (A n)) C l).subtype).codRestrict _
    fun F => by
      have hF := mem_maxwellSolutionSpace.mp F.property
      have hpot := divergencePotential_mem (l := l) hB hF.1
      obtain ⟨hdiv, hdivL⟩ := divergencePotential_identities hax hF.2
      refine mem_maxwellSolutionSpace.mpr ⟨fun i => ?_, hidden_symmetry (calculus n) hax hF.2 hdiv hdivL⟩
      exact (blochSpace T ρ).add_mem (diag_mem_blochSpace hF.1 l i)
        (partialDer_mem_blochSpace hpot i)

@[simp] theorem hiddenSymmetryMap_val {T : ℝ} {ρ : Vector n ℂ} (B : (A n)ˣ) (C : (A n)) (l : Vector n ℝ)
    (hB : (↑B : (A n)) ∈ blochSpace T 1)
    (hax : ∀ i, (calculus n).partialD i (↑B : (A n)) + c (l i) * (calculus n).partialD i C = 0)
    (F : maxwellSolutionSpace T ρ (↑B : (A n)) C l) :
    (hiddenSymmetryMap B C l hB hax F).val = diag l F.val + grad (calculus n) (divergencePotential B l F.val) :=
  rfl

theorem dielectric_mem_blochSpace_one {T : ℝ} {B C : (A n)}
    (hB : B ∈ blochSpace T 1) (hC : C ∈ blochSpace T 1) (l : Vector n ℝ) (i : Fin n) :
    dielectric B C l i ∈ blochSpace T 1 :=
  (blochSpace T 1).add_mem hB ((blochSpace T 1).smul_mem (l i) hC)



section SuccessorDimension

/-- Opposite face traces on the closed Bloch cell. -/
def FaceMultiplier (T : ℝ) (ρ : Vector (n + 1) ℂ) (f : (A (n + 1))) : Prop :=
  ∀ (i : Fin (n + 1)) (y : Fin n → ℝ),
    f.val (i.insertNth T y) = ρ i * f.val (i.insertNth 0 y)

theorem integral_div_zero (T : ℝ) (hT : 0 ≤ T) (W : Vector (n + 1) (A (n + 1)))
    (hface : ∀ (i : Fin (n + 1)) (y : Fin n → ℝ),
      (W i).val (i.insertNth T y) = (W i).val (i.insertNth 0 y)) :
    (∫ x in Set.Icc (0 : (X (n + 1))) (fun _ => T), (div (calculus (n + 1)) W).val x) = 0 := by
  have hcont : Continuous (fun x : (X (n + 1)) => ∑ i : Fin (n + 1), (fderiv ℝ (W i).val x) (dir i)) := by
    apply continuous_finset_sum
    intro i _
    exact (smooth (partialF i (W i))).continuous
  have h := integral_divergence_of_hasFDerivAt_off_countable' (0 : (X (n + 1))) (fun _ => T)
    (fun _ => hT) (fun i => (W i).val) (fun i => fderiv ℝ (W i).val) ∅ Set.countable_empty
    (fun i => (smooth (W i)).continuous.continuousOn)
    (fun x _ i => (differentiable (W i) x).hasFDerivAt)
    (hcont.continuousOn.integrableOn_compact isCompact_Icc)
  calc
    _ = ∫ x in Set.Icc (0 : X (n + 1)) (fun _ => T),
        ∑ i : Fin (n + 1), (fderiv ℝ (W i).val x) (dir i) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => cell_sum_apply x (fun i => partialDer i (W i))
    _ = 0 := h.trans (by simp [hface])

/-- The boundary contribution to the Green identity cancels for a common unitary Bloch phase. -/
theorem gradient_orthogonal (T : ℝ) (hT : 0 ≤ T) {ρ : Vector (n + 1) ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) (f : (A (n + 1))) (W : Vector (n + 1) (A (n + 1)))
    (hf : FaceMultiplier T ρ f) (hW : ∀ i, FaceMultiplier T ρ (W i))
    (hdiv : div (calculus (n + 1)) W = 0) :
    (∫ x in Set.Icc (0 : (X (n + 1))) (fun _ => T),
      ∑ i, star ((partialDer i f).val x) * (W i).val x) = 0 := by
  let flux : Vector (n + 1) (A (n + 1)) := fun i => conjugate f * W i
  have hfperiod (i : Fin (n + 1)) (y : Fin n → ℝ) :
      (flux i).val (i.insertNth T y) = (flux i).val (i.insertNth 0 y) := by
    change star (f.val _) * (W i).val _ = star (f.val _) * (W i).val _
    rw [hf i y, hW i i y, star_mul]
    calc
      _ = (star (ρ i) * ρ i) * (star (f.val (i.insertNth 0 y)) * (W i).val (i.insertNth 0 y)) := by ring
      _ = _ := by rw [hρ, one_mul]
  have hprod : div (calculus (n + 1)) flux = ∑ i, conjugate (partialDer i f) * W i := by
    have h := congrArg (fun z : (A (n + 1)) => conjugate f * z) hdiv
    change conjugate f * (∑ i, partialDer i (W i)) = conjugate f * 0 at h
    rw [Finset.mul_sum, mul_zero] at h
    change (∑ i, partialDer i (conjugate f * W i)) = _
    simp only [Derivation.leibniz, smul_eq_mul, partial_conjugate, Finset.sum_add_distrib, h, zero_add]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have h := integral_div_zero T hT flux hfperiod
  rw [hprod] at h
  simpa only [cell_sum_apply, conjugate] using h




theorem faceMultiplier_of_mem_blochSpace {T : ℝ} {ρ : Vector (n + 1) ℂ} {g : (A (n + 1))}
    (hg : g ∈ blochSpace T ρ) : FaceMultiplier T ρ g := by
  intro i y
  have he : i.insertNth 0 y + T • dir i = i.insertNth T y := by
    funext j
    induction j using i.succAboveCases with
    | x => simp [dir]
    | p j => simp [dir]
  exact he ▸ hg i (i.insertNth 0 y)



theorem energyForm_compression {T : ℝ} (hT : 0 ≤ T) {ρ : Vector (n + 1) ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) (l : Vector (n + 1) ℝ) (w : Vector (n + 1) (A (n + 1))) (F G : Vector (n + 1) (A (n + 1))) (f : (A (n + 1)))
    (hf : FaceMultiplier T ρ f) (hW : ∀ i, FaceMultiplier T ρ (w i * G i))
    (hdiv : div (calculus (n + 1)) (fun i => w i * G i) = 0) :
    (∑ i, energyForm T w i (diag l F + grad (calculus (n + 1)) f) G) =
      ∑ i, l i * energyForm T w i F G := by
  have horth := gradient_orthogonal T hT hρ f _ hf hW hdiv
  have hz : cellIntegral T (∑ i, conjugate (partialDer i f) * (w i * G i)) = 0 := by
    change (∫ x in Set.Icc (0 : X (n + 1)) (fun _ => T),
      (∑ i, conjugate (partialDer i f) * (w i * G i)).val x) = 0
    simp only [cell_sum_apply, conjugate] at *
    exact horth
  have hzero : (∑ i, (cellIntegral T (conjugate (partialDer i f) * (w i * G i))).re) = 0 := by
    have hh := congrArg Complex.re hz
    simpa [map_sum] using hh
  have terms (i : Fin (n + 1)) :
      conjugate ((diag l F + grad (calculus (n + 1)) f) i) * (w i * G i) =
        l i • (conjugate (F i) * (w i * G i)) +
        conjugate (partialDer i f) * (w i * G i) := by
    apply Subtype.ext
    funext x
    change star (((l i : ℂ) * (F i).val x) + (partialDer i f).val x) * ((w i).val x * (G i).val x) =
      l i • (star ((F i).val x) * ((w i).val x * (G i).val x)) +
      star ((partialDer i f).val x) * ((w i).val x * (G i).val x)
    simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Algebra.smul_def]
    change _ = (l i : ℂ) * _ + _
    ring
  simp only [energyForm, terms, map_add, map_smul, Complex.add_re, Complex.real_smul,
    Complex.re_ofReal_mul, Finset.sum_add_distrib, hzero, add_zero]


end SuccessorDimension

end MaxwellND.Smooth
