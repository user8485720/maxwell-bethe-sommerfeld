import MaxwellND.ScalarDimension

/-! Fourier cutoff for the smooth physical electric solution space. -/
noncomputable section
namespace MaxwellND.Smooth

open MeasureTheory Set
open MaxwellND.Floquet
open scoped InnerProductSpace ENNReal

variable {d : ℕ}

local instance electricDimensionCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance electricDimensionCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

private theorem mode_pairing (q : X d) (F D : Fin d → ℂ)
    (h : ∀ i, D i = (energy q : ℂ) * F i -
      (q i : ℂ) * ∑ j, (q j : ℂ) * F j) :
    energy q * ∑ i, (inner ℂ (F i) (D i)).re = ∑ i, ‖D i‖ ^ 2 := by
  let C : ℂ := ∑ j, (q j : ℂ) * F j
  have hdot : ∑ i, (q i : ℂ) * D i = 0 := by
    simp_rw [h]
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h₁ : (∑ i, (q i : ℂ) * ((energy q : ℂ) * F i)) = (energy q : ℂ) * C := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have h₂ : (∑ i, (q i : ℂ) * ((q i : ℂ) * C)) = (energy q : ℂ) * C := by
      simp only [energy, Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    change _ - (∑ i, (q i : ℂ) * ((q i : ℂ) * C)) = _
    rw [show (∑ i, (q i : ℂ) * ((energy q : ℂ) * F i)) = _ from h₁, h₂, sub_self]
  have he : ∀ i, (energy q : ℂ) * star (F i) = star (D i) + (q i : ℂ) * star C := by
    intro i
    rw [h i]
    change _ = star ((energy q : ℂ) * F i - (q i : ℂ) * C) + (q i : ℂ) * star C
    simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  have hz : (energy q : ℂ) * (∑ i, D i * star (F i)) = ∑ i, D i * star (D i) := by
    calc
      _ = ∑ i, D i * ((energy q : ℂ) * star (F i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = (∑ i, D i * star (D i)) + star C * (∑ i, (q i : ℂ) * D i) := by
        simp only [he, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [hdot, mul_zero, add_zero]
  have hr := congrArg Complex.re hz
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
  simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] at hr
  simpa only [Complex.inner, Complex.star_def] using hr

private def fieldCoordinate {P : ℝ} {k : X d} {B C : A d} {l : Vector d ℝ}
    (i : Fin d) : maxwellSolutionSpace P (coordinateCharacter P k) B C l →ₗ[ℝ] PhaseSpace P k where
  toFun F := ⟨F.val i, (mem_maxwellSolutionSpace.mp F.property).1 i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def fluxCoordinate {P : ℝ} {k : X d} {B C : A d} {l : Vector d ℝ}
    (hP : ∀ i, dielectric B C l i ∈ blochSpace P 1)
    (F : maxwellSolutionSpace P (coordinateCharacter P k) B C l) (i : Fin d) : PhaseSpace P k :=
  ⟨dielectric B C l i * (fieldCoordinate i F).val,
    mul_mem_blochSpace (hP i) (fieldCoordinate i F).property⟩

private theorem electric_mode_formula {P : ℝ} (hP : P ≠ 0) {k : X d} {B C : A d}
    {l : Vector d ℝ} (hw : ∀ i, dielectric B C l i ∈ blochSpace P 1)
    (F : maxwellSolutionSpace P (coordinateCharacter P k) B C l)
    (m : Lattice d) (i : Fin d) :
    let q := wave (2 * Real.pi / P) k m
    let f := fun j => axialFourier hP k (fieldCoordinate j F) m
    axialFourier hP k (fluxCoordinate hw F i) m =
      (energy q : ℂ) * f i - (q i : ℂ) * ∑ j, (q j : ℂ) * f j := by
  let q := wave (2 * Real.pi / P) k m
  let f := fun j => axialFourier hP k (fieldCoordinate j F) m
  let E := fun j => fieldCoordinate j F
  let ev : LatticeL2 d →ₗ[ℝ] ℂ :=
    { toFun := fun u => u m, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let T : PhaseSpace P k →ₗ[ℝ] ℂ := ev.comp (axialFourier hP k)
  have hsum : fluxCoordinate hw F i =
      ∑ j, (phasePartial j (phasePartial i (E j)) - phasePartial j (phasePartial j (E i))) := by
    apply Subtype.ext
    change (fluxCoordinate hw F i).val = (blochSpace P (coordinateCharacter P k)).subtype
      (∑ j, (phasePartial j (phasePartial i (E j)) - phasePartial j (phasePartial j (E i))))
    rw [map_sum (blochSpace P (coordinateCharacter P k)).subtype]
    have he := congrFun (mem_maxwellSolutionSpace.mp F.property).2 i
    change electricOperator (calculus d) F.val i = dielectric B C l i * F.val i at he
    change (dielectric B C l i * F.val i) =
      ∑ j, (partialDer j (partialDer i (F.val j)) - partialDer j (partialDer j (F.val i)))
    rw [← he]
    simp only [electricOperator, exteriorOne, map_sub, calculus]
  have heval (a b : Fin d) (u : PhaseSpace P k) :
      T (phasePartial a (phasePartial b u)) =
        -((q a : ℂ) * (q b : ℂ) * T u) := by
    change axialFourier hP k (phasePartial a (phasePartial b u)) m = _
    rw [axialFourier_partial, axialFourier_partial]
    change (Complex.I * (q a : ℂ)) * ((Complex.I * (q b : ℂ)) * T u) = _
    linear_combination ((q a : ℂ) * (q b : ℂ) * T u) * Complex.I_sq
  change T (fluxCoordinate hw F i) = (energy q : ℂ) * T (E i) -
    (q i : ℂ) * ∑ j, (q j : ℂ) * T (E j)
  calc
    _ = ∑ j, ((q j : ℂ)^2 * T (E i) - (q i : ℂ) * ((q j : ℂ) * T (E j))) := by
      rw [hsum, map_sum T]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_sub T, heval, heval]
      ring
    _ = _ := by
      simp only [energy, Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_mul,
        Finset.mul_sum, Finset.sum_sub_distrib]

private theorem frequency_norm_sq {ι : Type*} (u : lp (fun _ : ι => ℂ) 2) :
    HasSum (fun i => ‖u i‖ ^ 2) (‖u‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) u

private theorem mode_sum_estimate {P : ℝ} (hP : 0 < P) {k : X d}
    {B C : A d} {l : Vector d ℝ}
    (hw : ∀ i, dielectric B C l i ∈ blochSpace P 1)
    (F : maxwellSolutionSpace P (coordinateCharacter P k) B C l)
    {R : ℝ} (hR : 0 < R)
    (hzero : ∀ m ∈ lowModes (by positivity : 0 < 2 * Real.pi / P) k R, ∀ i,
      axialFourier hP.ne' k (fieldCoordinate i F) m = 0) :
    R * (∑ i, (inner ℂ (axialFourier hP.ne' k (fieldCoordinate i F))
         (axialFourier hP.ne' k (fluxCoordinate hw F i))).re) ≤
         ∑ i, ‖axialFourier hP.ne' k (fluxCoordinate hw F i)‖ ^ 2 := by
  let f := fun i => axialFourier hP.ne' k (fieldCoordinate i F)
  let g := fun i => axialFourier hP.ne' k (fluxCoordinate hw F i)
  have hpoint (m : Lattice d) :
      R * (∑ i, (inner ℂ (f i m) (g i m)).re) ≤ ∑ i, ‖g i m‖ ^ 2 := by
    let q := wave (2 * Real.pi / P) k m
    have he (i : Fin d) : g i m = (energy q : ℂ) * f i m -
        (q i : ℂ) * ∑ j, (q j : ℂ) * f j m :=
      electric_mode_formula hP.ne' hw F m i
    by_cases hn : m ∈ lowModes (by positivity : 0 < 2 * Real.pi / P) k R
    · have hf (i : Fin d) : f i m = 0 := hzero m hn i
      simp only [hf, inner_zero_left, Complex.zero_re, Finset.sum_const_zero, mul_zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · have hq : R ≤ energy q := le_of_lt (lt_of_not_ge (by simpa only [mem_lowModes] using hn))
      have hp := mode_pairing q (fun i => f i m) (fun i => g i m) he
      have hnrm : 0 ≤ ∑ i, (inner ℂ (f i m) (g i m)).re := by
        apply nonneg_of_mul_nonneg_right (a := energy q) _ (hR.trans_le hq)
        rw [hp]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact (mul_le_mul_of_nonneg_right hq hnrm).trans_eq hp
  have hl : HasSum (fun m : Lattice d => ∑ i, (inner ℂ (f i m) (g i m)).re)
      (∑ i, (inner ℂ (f i) (g i)).re) :=
    hasSum_sum fun i _ => Complex.hasSum_re (lp.hasSum_inner (f i) (g i))
  have hr : HasSum (fun m : Lattice d => ∑ i, ‖g i m‖ ^ 2) (∑ i, ‖g i‖ ^ 2) :=
    hasSum_sum fun i _ => frequency_norm_sq (g i)
  exact hasSum_le hpoint (hl.mul_left R) hr

private theorem fourier_weight_estimate {P : ℝ} (hP : P ≠ 0) (k : X d)
    {B C : A d} {l : Vector d ℝ} (hw : ∀ i, dielectric B C l i ∈ blochSpace P 1)
    (F : maxwellSolutionSpace P (coordinateCharacter P k) B C l) (i : Fin d)
    {m M : ℝ} (hm : 0 < m)
    (hreal : ∀ i x, star ((dielectric B C l i).val x) = (dielectric B C l i).val x)
    (hbound : ∀ i x, m ≤ ((dielectric B C l i).val x).re ∧ ((dielectric B C l i).val x).re ≤ M) :
    let f := axialFourier hP k (fieldCoordinate i F)
    let g := axialFourier hP k (fluxCoordinate hw F i)
    m * ‖f‖^2 ≤ (inner ℂ f g).re ∧ ‖g‖ ≤ M * ‖f‖ := by
  let u := torusUngauge hP k (fieldCoordinate i F)
  let v := torusUngauge hP k (fluxCoordinate hw F i)
  have hvalue (q : BrillouinTorus d) : ∃ a : ℝ, m ≤ a ∧ a ≤ M ∧ v q = (a : ℂ) * u q := by
    obtain ⟨x, rfl⟩ := cellProjection_surjective hP q
    let w := (dielectric B C l i).val x
    refine ⟨w.re, (hbound i x).1, (hbound i x).2, ?_⟩
    dsimp only [u, v]
    rw [torusUngauge_projection, torusUngauge_projection]
    change w * ((fieldCoordinate i F).val.val x) / phase k x = _
    rw [mul_div_assoc, Complex.conj_eq_iff_re.mp (hreal i x)]
  let f := torusLp u
  let g := torusLp v
  have hF : f =ᵐ[volume] u := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume u
  have hG : g =ᵐ[volume] v := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume v
  have hpair : m * ‖f‖^2 ≤ (inner ℂ f g).re := by
    have hf := L2.integrable_inner (𝕜 := ℂ) f f
    have hg := L2.integrable_inner (𝕜 := ℂ) f g
    change m * ‖f‖^2 ≤ RCLike.re (inner ℂ f g)
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, L2.inner_def,
      ← integral_re hf, ← integral_re hg, ← integral_const_mul]
    apply integral_mono_ae (hf.re.const_mul _) hg.re
    filter_upwards [hF, hG] with q hq₁ hq₂
    rw [hq₁, hq₂]
    obtain ⟨a, ha, _, he⟩ := hvalue q
    rw [he]
    change m * (inner ℂ (u q) (u q)).re ≤ (inner ℂ (u q) ((a : ℂ) • u q)).re
    rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    apply mul_le_mul_of_nonneg_right ha
    change 0 ≤ RCLike.re (inner ℂ (u q) (u q))
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact sq_nonneg _
  have hnorm : ‖g‖ ≤ M * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hF, hG] with q hq₁ hq₂
    rw [hq₁, hq₂]
    obtain ⟨a, ha, hMa, he⟩ := hvalue q
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm.le.trans ha)]
    exact mul_le_mul_of_nonneg_right hMa (norm_nonneg _)
  change (m * ‖latticeFourier.symm f‖^2 ≤ (inner ℂ (latticeFourier.symm f)
    (latticeFourier.symm g)).re) ∧ ‖latticeFourier.symm g‖ ≤ M * ‖latticeFourier.symm f‖
  simpa only [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.inner_map_map] using
    And.intro hpair hnorm

/-- Restricting the electric Fourier coefficients of every smooth mode to a
finite reciprocal ball is injective for a positive bounded diagonal dielectric. -/
theorem finiteDimensional_maxwellSolutionSpace {P : ℝ} (hP : 0 < P) (k : X d)
    (B C : A d) (l : Vector d ℝ)
    (hw : ∀ i, dielectric B C l i ∈ blochSpace P 1)
    {m M : ℝ} (hm : 0 < m)
    (hreal : ∀ i x, star ((dielectric B C l i).val x) = (dielectric B C l i).val x)
    (hbound : ∀ i x, m ≤ ((dielectric B C l i).val x).re ∧ ((dielectric B C l i).val x).re ≤ M) :
    FiniteDimensional ℝ (maxwellSolutionSpace P (coordinateCharacter P k) B C l) := by
  let U := maxwellSolutionSpace P (coordinateCharacter P k) B C l
  let R := (M^2 + 1) / m
  have hR : 0 < R := by dsimp [R]; positivity
  let D := ↥(lowModes (by positivity : 0 < 2 * Real.pi / P) k R)
  let restrict : U →ₗ[ℝ] (D × Fin d → ℂ) :=
    { toFun := fun F p => axialFourier hP.ne' k (fieldCoordinate p.2 F) p.1.val
      map_add' := by intro F G; ext p; simp only [map_add, lp.coeFn_add, Pi.add_apply]
      map_smul' := by intro r F; ext p; simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply] }
  letI : Fintype D := by
    change Fintype ↥(lowModes (by positivity : 0 < 2 * Real.pi / P) k R)
    infer_instance
  refine FiniteDimensional.of_injective restrict ?_
  intro F₁ F₂ hEq
  apply sub_eq_zero.mp
  let F := F₁ - F₂
  change F = 0
  have hzero : restrict F = 0 := by
    change restrict (F₁ - F₂) = 0
    rw [map_sub restrict, hEq, sub_self]
  have hc := mode_sum_estimate hP hw F hR
    (fun u hu i => congrFun hzero (⟨u, hu⟩, i))
  let f := fun i => axialFourier hP.ne' k (fieldCoordinate i F)
  let g := fun i => axialFourier hP.ne' k (fluxCoordinate hw F i)
  have hl : m * (∑ i, ‖f i‖^2) ≤ ∑ i, (inner ℂ (f i) (g i)).re := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (fourier_weight_estimate hP.ne' k hw F i hm hreal hbound).1
  have hu : (∑ i, ‖g i‖^2) ≤ M^2 * ∑ i, ‖f i‖^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (fourier_weight_estimate hP.ne' k hw F i hm hreal hbound).2 2
  have hh := ((mul_le_mul_of_nonneg_left hl hR.le).trans hc).trans hu
  rw [← mul_assoc, show R * m = M^2 + 1 from div_mul_cancel₀ _ hm.ne'] at hh
  have hs : ∑ i, ‖f i‖^2 ≤ 0 := by linarith
  apply Subtype.ext
  funext i
  have hi := (Finset.single_le_sum (f := fun j => ‖f j‖^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hs
  have hf : f i = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (f i)]
  exact congrArg Subtype.val (axialFourier_injective hP.ne' k
    (hf.trans ((axialFourier hP.ne' k).map_zero.symm)))

end MaxwellND.Smooth
