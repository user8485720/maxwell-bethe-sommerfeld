import Maxwell.Fiber

/-! # Fourier coordinates for the vector-valued ( L² ) cell -/

noncomputable section
namespace Maxwell.Fiber

open MeasureTheory Filter Set Topology
open scoped ENNReal Topology ContDiff

set_option maxHeartbeats 800000

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev CellTorusL2 := Lp Polarization 2 (volume : Measure Bloch.BrillouinTorus)

private theorem summable_cell_mode (c : CellL2) :
    Summable fun n : Lattice => ‖c n‖ ^ 2 := by
  simpa using (lp.hasSum_norm (p := 2) (by norm_num) c).summable

private def modeComponent (c : CellL2) (i : Axis) : Bloch.LatticeL2 :=
  ⟨fun n => c n i, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2 <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (summable_cell_mode c).of_nonneg_of_le (fun _ => sq_nonneg _) fun n =>
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
        (by simpa using PiLp.norm_apply_le (c n) i)⟩

private def assembleModes (c : PiLp 2 (fun _ : Axis => Bloch.LatticeL2)) : CellL2 :=
  ⟨fun n => WithLp.toLp 2 (fun i => c i n),
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2 <| by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, PiLp.norm_sq_eq_of_L2]
      exact summable_sum fun i _ => by
        simpa using (lp.hasSum_norm (p := 2) (by norm_num) (c i)).summable⟩

private def modeComponents : CellL2 ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Axis => Bloch.LatticeL2) where
  toFun c := WithLp.toLp 2 (modeComponent c)
  invFun := assembleModes
  left_inv c := by apply Subtype.ext; funext n; apply PiLp.ext; intro i; rfl
  right_inv c := by apply PiLp.ext; intro i; apply Subtype.ext; rfl
  map_add' c d := by apply PiLp.ext; intro i; apply Subtype.ext; rfl
  map_smul' a c := by apply PiLp.ext; intro i; apply Subtype.ext; rfl
  norm_map' c := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    have h (i : Axis) : HasSum (fun n : Lattice => ‖c n i‖ ^ 2) (‖modeComponent c i‖ ^ 2) := by
      simpa using lp.hasSum_norm (p := 2) (by norm_num) (modeComponent c i)
    have hs : HasSum (fun n : Lattice => ∑ i : Axis, ‖c n i‖ ^ 2)
         (∑ i : Axis, ‖modeComponent c i‖ ^ 2) :=
      hasSum_sum fun i _ => h i
    simp_rw [← PiLp.norm_sq_eq_of_L2] at hs
    exact hs.unique (by simpa using lp.hasSum_norm (p := 2) (by norm_num) c)

theorem cellTorus_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : Lp E 2 (volume : Measure Bloch.BrillouinTorus)) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  have hi := L2.integrable_inner (𝕜 := ℂ) u u
  calc
    _ = (inner ℂ u u).re := (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
    _ = ∫ x, (inner ℂ (u x) (u x)).re := (integral_re hi).symm
    _ = _ := integral_congr_ae (.of_forall fun x => inner_self_eq_norm_sq (𝕜 := ℂ) (u x))

private def torusComponent (u : CellTorusL2) (i : Axis) : Bloch.BrillouinL2 :=
  ((Lp.memLp u).eval_piLp i).toLp (fun x => u x i)

private def assembleTorus (u : PiLp 2 (fun _ : Axis => Bloch.BrillouinL2)) : CellTorusL2 :=
  (MemLp.of_eval_piLp fun i => Lp.memLp (u i)).toLp (fun x => WithLp.toLp 2 (fun i => u i x))

private theorem torusComponent_ae (u : CellTorusL2) (i : Axis) :
    torusComponent u i =ᵐ[volume] fun x => u x i :=
  MemLp.coeFn_toLp _

private theorem assembleTorus_ae (u : PiLp 2 (fun _ : Axis => Bloch.BrillouinL2)) :
    assembleTorus u =ᵐ[volume] fun x => WithLp.toLp 2 (fun i => u i x) :=
  MemLp.coeFn_toLp _

private def torusComponents : CellTorusL2 ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Axis => Bloch.BrillouinL2) where
  toFun u := WithLp.toLp 2 (torusComponent u)
  invFun := assembleTorus
  left_inv u := by
    apply Lp.ext
    filter_upwards [assembleTorus_ae (WithLp.toLp 2 (torusComponent u)),
      ae_all_iff.mpr (torusComponent_ae u)] with x hx h
    exact hx.trans (PiLp.ext fun i => h i)
  right_inv u := by
    apply PiLp.ext
    intro i
    apply Lp.ext
    filter_upwards [torusComponent_ae (assembleTorus u) i, assembleTorus_ae u] with x hx h
    exact hx.trans (congrArg (fun v : Polarization => v i) h)
  map_add' u v := by
    apply PiLp.ext
    intro i
    apply Lp.ext
    filter_upwards [torusComponent_ae (u + v) i, torusComponent_ae u i, torusComponent_ae v i,
      Lp.coeFn_add u v, Lp.coeFn_add (torusComponent u i) (torusComponent v i)] with x h₀ h₁ h₂ h₃ h₄
    change torusComponent (u + v) i x = (torusComponent u i + torusComponent v i) x
    rw [h₀, h₃, h₄, Pi.add_apply, Pi.add_apply, PiLp.add_apply, h₁, h₂]
  map_smul' a u := by
    apply PiLp.ext
    intro i
    apply Lp.ext
    filter_upwards [torusComponent_ae (a • u) i, torusComponent_ae u i, Lp.coeFn_smul a u,
      Lp.coeFn_smul a (torusComponent u i)] with x h₀ h₁ h₂ h₃
    change torusComponent (a • u) i x = (a • torusComponent u i) x
    rw [h₀, h₂, h₃, Pi.smul_apply, Pi.smul_apply, PiLp.smul_apply, h₁]
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, cellTorus_norm_sq]
    change (∑ i, ‖torusComponent u i‖ ^ 2) = _
    simp_rw [cellTorus_norm_sq (torusComponent u _)]
    have h (i : Axis) : Integrable (fun x => ‖torusComponent u i x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (torusComponent u i)).1).mp
        (Lp.memLp (torusComponent u i))
    rw [← integral_finset_sum _ (fun i _ => h i)]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (torusComponent_ae u)] with x hx
    simp [PiLp.norm_sq_eq_of_L2, hx]

/-- Vector Fourier synthesis on the unit torus with Haar probability measure. -/
def cellFourier : CellL2 ≃ₗᵢ[ℂ] CellTorusL2 :=
  modeComponents.trans <| (LinearIsometryEquiv.piLpCongrRight 2 fun _ : Axis => Bloch.latticeFourier).trans
    torusComponents.symm

theorem cellFourier_symm_apply (u : CellTorusL2) (n : Lattice) (i : Axis) :
    cellFourier.symm u n i = UnitAddTorus.mFourierCoeff (fun x => u x i) n := by
  change Bloch.latticeFourier.symm (torusComponent u i) n = _
  rw [← Bloch.latticeFourier_coeff (Bloch.latticeFourier.symm (torusComponent u i))]
  simp only [LinearIsometryEquiv.apply_symm_apply]
  apply integral_congr_ae
  filter_upwards [torusComponent_ae u i] with x hx
  simp [hx]

/-- Fractional physical coordinates on the unit torus for a cell of side length `T`. -/
def cellProjection (T : ℝ) (x : Bloch.Space) : Bloch.BrillouinTorus :=
  fun i => ((x i / T : ℝ) : UnitAddCircle)

private theorem cellProjection_add (T : ℝ) (x y : Bloch.Space) :
    cellProjection T (x + y) = cellProjection T x + cellProjection T y := by
  funext i
  simp only [cellProjection, Pi.add_apply, add_div, AddCircle.coe_add]

private theorem quotient_cellProjection {T : ℝ} (hT : T ≠ 0) :
    IsQuotientMap (cellProjection T) := by
  let q : Bloch.Space → Bloch.BrillouinTorus := fun x i => (x i : UnitAddCircle)
  have hq : IsOpenQuotientMap q :=
    ⟨fun y => by
      have hx (i : Axis) : ∃ x : ℝ, (x : UnitAddCircle) = y i :=
        QuotientAddGroup.mk_surjective (y i)
      choose x hx using hx
      exact ⟨x, funext hx⟩,
     continuous_pi (fun _ => QuotientAddGroup.continuous_mk.comp (continuous_apply _)),
     IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
       (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)⟩
  let e : Bloch.Space ≃ₜ Bloch.Space := Homeomorph.smulOfNeZero T⁻¹ (inv_ne_zero hT)
  have h : cellProjection T = q ∘ e := by
    funext x i
    change ((x i / T : ℝ) : UnitAddCircle) = ((T⁻¹ * x i : ℝ) : UnitAddCircle)
    rw [div_eq_inv_mul]
  rw [h]
  exact hq.isQuotientMap.comp e.isQuotientMap

theorem cellProjection_surjective {T : ℝ} (hT : T ≠ 0) : Function.Surjective (cellProjection T) :=
  (quotient_cellProjection hT).surjective

private theorem periodic_of_projection_eq {T : ℝ} (hT : T ≠ 0) {f : Bloch.ScalarField}
    (hf : Bloch.Periodic T f) {x y : Bloch.Space} (h : cellProjection T x = cellProjection T y) :
    f x = f y := by
  have hsub (i : Axis) : (((y i - x i) / T : ℝ) : UnitAddCircle) = 0 := by
    have hi := congrFun h i
    change ((x i / T : ℝ) : UnitAddCircle) = ((y i / T : ℝ) : UnitAddCircle) at hi
    rw [sub_div, AddCircle.coe_sub, ← hi, sub_self]
  choose n hn using fun i => ((AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp (hsub i))
  have he : x + Bloch.latticeVector T n = y := by
    funext i
    have hni := hn i
    simp only [zsmul_eq_mul, mul_one] at hni
    rw [eq_div_iff hT] at hni
    simp only [Pi.add_apply, Bloch.latticeVector]
    linarith [hni]
  exact ((congrArg f he).symm.trans (hf n x)).symm

private def cellRepresentative {T : ℝ} (hT : T ≠ 0) : Bloch.BrillouinTorus → Bloch.Space :=
  Function.surjInv (quotient_cellProjection hT).surjective

private theorem cellProjection_representative {T : ℝ} (hT : T ≠ 0) (x : Bloch.BrillouinTorus) :
    cellProjection T (cellRepresentative hT x) = x :=
  Function.rightInverse_surjInv (quotient_cellProjection hT).surjective x

/-- The continuous torus function associated with a continuous periodic scalar. -/
def descendCell {T : ℝ} (hT : T ≠ 0) {f : Bloch.ScalarField}
    (hf : Bloch.Periodic T f) (hc : Continuous f) : C(Bloch.BrillouinTorus, ℂ) where
  toFun x := f (cellRepresentative hT x)
  continuous_toFun := (quotient_cellProjection hT).continuous_iff.mpr <|
    hc.congr fun _ => periodic_of_projection_eq hT hf (cellProjection_representative hT _).symm

@[simp] theorem descendCell_projection {T : ℝ} (hT : T ≠ 0) {f : Bloch.ScalarField}
    (hf : Bloch.Periodic T f) (hc : Continuous f) (x : Bloch.Space) :
    descendCell hT hf hc (cellProjection T x) = f x :=
  periodic_of_projection_eq hT hf (cellProjection_representative hT _)

/-- The Haar mean of a periodic coordinate derivative vanishes. -/
theorem integral_descendCell_partialD {T : ℝ} (hT : T ≠ 0) {f : Bloch.ScalarField}
    (hf : Bloch.Periodic T f) (hc : ContDiff ℝ 2 f) (j : Axis) :
    ∫ x, descendCell hT (hf.partialD j) (Bloch.contDiff_partialD j hc).continuous x = 0 := by
  let g := descendCell hT hf hc.continuous
  let g' := descendCell hT (hf.partialD j) (Bloch.contDiff_partialD j hc).continuous
  let s (t : ℝ) := cellProjection T (t • Bloch.axisVector j)
  let F (t : ℝ) (x : Bloch.BrillouinTorus) : ℂ := g (x + s t)
  let D (t : ℝ) (x : Bloch.BrillouinTorus) : ℂ := g' (x + s t)
  have hF (t : ℝ) : Continuous (F t) := g.continuous.comp (continuous_id.add continuous_const)
  have hD (t : ℝ) : Continuous (D t) := g'.continuous.comp (continuous_id.add continuous_const)
  have hzero : s 0 = 0 := by ext i; simp [s, cellProjection]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn g'.continuous.continuousOn
  have hd (x : Bloch.BrillouinTorus) (t : ℝ) : HasDerivAt (fun v => F v x) (D t x) t := by
    obtain ⟨y, rfl⟩ := (quotient_cellProjection hT).surjective x
    have heq (v : ℝ) : cellProjection T y + s v = cellProjection T (y + v • Bloch.axisVector j) :=
      (cellProjection_add _ _ _).symm
    simp only [F, D, heq, g, g', descendCell_projection]
    have ht : HasDerivAt (fun v : ℝ => y + v • Bloch.axisVector j) (Bloch.axisVector j) t := by
      simpa only [id_eq, one_smul] using
        (((hasDerivAt_id t).smul_const (Bloch.axisVector j)).const_add y)
    exact ((hc.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t ht
  have hIntegral := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure Bloch.BrillouinTorus)) (F := F) (F' := D) (x₀ := (0 : ℝ)) (s := Set.univ) (bound := fun _ => C) univ_mem
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hD 0).aestronglyMeasurable (ae_of_all _ fun x t _ => hC (x + s t) (Set.mem_univ _))
    (integrable_const C) (ae_of_all _ fun x t _ => hd x t)).2
  have hconst : (fun t : ℝ => ∫ x, F t x) = fun _ => ∫ x, g x := by
    funext t
    exact integral_add_right_eq_self (fun x => g x) (s t)
  rw [hconst] at hIntegral
  have hz := hIntegral.unique (hasDerivAt_const (0 : ℝ) (∫ x, g x))
  simpa only [D, hzero, add_zero] using hz

private theorem mFourier_cellProjection (T : ℝ) (n : Lattice) (x : Bloch.Space) :
    UnitAddTorus.mFourier n (cellProjection T x) =
      Bloch.phase (wave (2 * Real.pi / T) 0 n) x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, cellProjection, fourier_coe_apply,
    Bloch.phase, Bloch.exponent_apply, wave, Pi.zero_apply, add_zero, ← Complex.exp_sum,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

/-- Fourier coefficient of a continuous periodic scalar on its physical cell. -/
def cellCoefficient {T : ℝ} (hT : T ≠ 0) {f : Bloch.ScalarField}
    (hf : Bloch.Periodic T f) (hc : Continuous f) (n : Lattice) : ℂ :=
  UnitAddTorus.mFourierCoeff (descendCell hT hf hc) n

/-- The Fourier coefficient of a periodic partial derivative is the
corresponding reciprocal wavevector component times `i`. -/
theorem cellCoefficient_partialD {T : ℝ} (hT : T ≠ 0) {f : Bloch.ScalarField}
    (hf : Bloch.Periodic T f) (hc : ContDiff ℝ 2 f) (j : Axis) (n : Lattice) :
    cellCoefficient hT (hf.partialD j) (Bloch.contDiff_partialD j hc).continuous n =
      (Complex.I * (wave (2 * Real.pi / T) 0 n j : ℂ)) *
        cellCoefficient hT hf hc.continuous n := by
  let p := wave (2 * Real.pi / T) 0 (-n)
  let w := Bloch.phase p
  have hw (x : Bloch.Space) : w x = UnitAddTorus.mFourier (-n) (cellProjection T x) :=
    (mFourier_cellProjection T (-n) x).symm
  have hperw : Bloch.Periodic T w := by
    intro m x
    have hlat : cellProjection T (Bloch.latticeVector T m) = 0 := by
      funext i
      change (((T * (m i : ℝ)) / T : ℝ) : UnitAddCircle) = 0
      rw [mul_div_cancel_left₀ _ hT]
      exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨m i, by simp [zsmul_eq_mul]⟩
    rw [hw, hw, cellProjection_add, hlat, add_zero]
  have hprod : Bloch.Periodic T (w * f) := fun m x => by simp [Pi.mul_apply, hperw m x, hf m x]
  have hs : ContDiff ℝ 2 (w * f) := (Bloch.contDiff_phase p).mul hc
  have hder := integral_descendCell_partialD hT hprod hs j
  let a : ℂ := Complex.I * (wave (2 * Real.pi / T) 0 n j : ℂ)
  let g₁ := descendCell hT (hf.partialD j) (Bloch.contDiff_partialD j hc).continuous
  let g₀ := descendCell hT hf hc.continuous
  let b := UnitAddTorus.mFourier (-n)
  have hfun (q : Bloch.BrillouinTorus) :
      descendCell hT (hprod.partialD j) (Bloch.contDiff_partialD j hs).continuous q =
        b q * g₁ q - a * (b q * g₀ q) := by
    obtain ⟨x, rfl⟩ := (quotient_cellProjection hT).surjective q
    simp only [g₁, g₀, b, descendCell_projection]
    rw [← hw]
    have hd := congrFun (Bloch.partialD_gauge p j (hc.differentiable (by norm_num))) x
    change Bloch.partialD j (Bloch.gauge p f) x =
      Bloch.phase p x * Bloch.partialD j f x - a * (Bloch.phase p x * f x)
    rw [hd]
    simp [Bloch.gauge, Bloch.covD, a, p, wave]
    ring
  have hb₀ : Integrable (fun q => b q * g₀ q) := (b.continuous.mul g₀.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hb₁ : Integrable (fun q => b q * g₁ q) := (b.continuous.mul g₁.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  simp only [hfun, integral_sub hb₁ (hb₀.const_mul a), integral_const_mul] at hder
  exact sub_eq_zero.mp hder

/-- The Fourier coefficient of a periodic covariant derivative includes the
physical Bloch wavevector shift. -/
theorem cellCoefficient_covD {T : ℝ} (hT : T ≠ 0) {f : Bloch.ScalarField}
    (hf : Bloch.Periodic T f) (hc : ContDiff ℝ 2 f) (k : Wave) (j : Axis) (n : Lattice) :
    cellCoefficient hT (hf.covD k j) (Bloch.contDiff_covD k j hc).continuous n =
      (Complex.I * (wave (2 * Real.pi / T) k n j : ℂ)) *
        cellCoefficient hT hf hc.continuous n := by
  let c : ℂ := Complex.I * (k j : ℂ)
  let g₁ := descendCell hT (hf.partialD j) (Bloch.contDiff_partialD j hc).continuous
  let g₀ := descendCell hT hf hc.continuous
  let b := UnitAddTorus.mFourier (-n)
  have hg (x : Bloch.BrillouinTorus) :
      descendCell hT (hf.covD k j) (Bloch.contDiff_covD k j hc).continuous x =
        g₁ x + c * g₀ x := rfl
  have hb₀ : Integrable (fun q => b q * g₀ q) := (b.continuous.mul g₀.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hb₁ : Integrable (fun q => b q * g₁ q) := (b.continuous.mul g₁.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hmul (q : Bloch.BrillouinTorus) : b q * (g₁ q + c * g₀ q) =
      b q * g₁ q + c * (b q * g₀ q) := by ring
  change (∫ q, b q * descendCell hT (hf.covD k j) (Bloch.contDiff_covD k j hc).continuous q) = _
  simp only [hg, hmul, integral_add hb₁ (hb₀.const_mul c), integral_const_mul]
  change cellCoefficient hT (hf.partialD j) (Bloch.contDiff_partialD j hc).continuous n +
    c * cellCoefficient hT hf hc.continuous n = _
  rw [cellCoefficient_partialD hT hf hc j n]
  simp [c, wave]
  ring

private theorem periodic_sub {T : ℝ} {f g : Bloch.ScalarField}
    (hf : Bloch.Periodic T f) (hg : Bloch.Periodic T g) : Bloch.Periodic T (f - g) :=
  fun n x => by simp [Pi.sub_apply, hf n x, hg n x]

private theorem cellCoefficient_sub {T : ℝ} (hT : T ≠ 0) {f g : Bloch.ScalarField}
    (hf : Bloch.Periodic T f) (hg : Bloch.Periodic T g)
    (hc : Continuous f) (hd : Continuous g) (n : Lattice) :
    cellCoefficient hT (periodic_sub hf hg) (hc.sub hd) n =
      cellCoefficient hT hf hc n - cellCoefficient hT hg hd n := by
  let b := UnitAddTorus.mFourier (-n)
  let F := descendCell hT hf hc
  let G := descendCell hT hg hd
  have hiF : Integrable (fun q => b q * F q) := (b.continuous.mul F.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hiG : Integrable (fun q => b q * G q) := (b.continuous.mul G.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  change (∫ q, b q * (F q - G q)) = (∫ q, b q * F q) - (∫ q, b q * G q)
  simpa only [mul_sub] using integral_sub hiF hiG

/-- Assemble a continuous periodic vector as a Haar `L²` field on the unit torus. -/
def cellVector {T : ℝ} (hT : T ≠ 0) {F : Bloch.VectorField}
    (hp : ∀ i, Bloch.Periodic T (F i)) (hc : ∀ i, Continuous (F i)) : CellTorusL2 :=
  assembleTorus (WithLp.toLp 2 (fun i => (descendCell hT (hp i) (hc i)).toLp 2 volume ℂ))

theorem cellVector_ae {T : ℝ} (hT : T ≠ 0) {F : Bloch.VectorField}
    (hp : ∀ i, Bloch.Periodic T (F i)) (hc : ∀ i, Continuous (F i)) :
    cellVector hT hp hc =ᵐ[volume] fun q => WithLp.toLp 2 (fun i => descendCell hT (hp i) (hc i) q) := by
  filter_upwards [assembleTorus_ae (WithLp.toLp 2 (fun i =>
    (descendCell hT (hp i) (hc i)).toLp 2 volume ℂ)),
    ae_all_iff.mpr (fun i => ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume (descendCell hT (hp i) (hc i)))] with q h₁ h₂
  exact h₁.trans (PiLp.ext fun i => h₂ i)

/-- The inverse Fourier map on a continuous periodic vector is the vector of
the scalar Fourier coefficients of its components. -/
theorem cellFourier_symm_cellVector {T : ℝ} (hT : T ≠ 0) {F : Bloch.VectorField}
    (hp : ∀ i, Bloch.Periodic T (F i)) (hc : ∀ i, Continuous (F i)) (n : Lattice) (i : Axis) :
    cellFourier.symm (cellVector hT hp hc) n i = cellCoefficient hT (hp i) (hc i) n := by
  rw [cellFourier_symm_apply]
  apply integral_congr_ae
  filter_upwards [cellVector_ae hT hp hc] with q h
  change UnitAddTorus.mFourier (-n) q * cellVector hT hp hc q i =
    UnitAddTorus.mFourier (-n) q * descendCell hT (hp i) (hc i) q
  exact congrArg (UnitAddTorus.mFourier (-n) q * ·) (congrArg (fun v : Polarization => v i) h)

/-- Every smooth periodic field has the classical Fourier curl symbol on all modes. -/
theorem cellFourier_covCurl {T : ℝ} (hT : T ≠ 0) {F : Bloch.VectorField}
    (hp : ∀ i, Bloch.Periodic T (F i)) (hc : ∀ i, ContDiff ℝ 2 (F i))
    (k : Wave) (n : Lattice) :
    cellFourier.symm (cellVector hT (Bloch.periodic_covCurl hp k)
      (fun i => (Bloch.contDiff_covCurl k hc i).continuous)) n =
      curl (wave (2 * Real.pi / T) k n)
        (cellFourier.symm (cellVector hT hp (fun i => (hc i).continuous)) n) := by
  have hcoef (a b j l : Axis) :
      cellCoefficient hT (periodic_sub ((hp b).covD k a) ((hp l).covD k j))
        ((Bloch.contDiff_covD k a (hc b)).continuous.sub
          (Bloch.contDiff_covD k j (hc l)).continuous) n =
      Complex.I * (wave (2 * Real.pi / T) k n a *
        cellFourier.symm (cellVector hT hp (fun i => (hc i).continuous)) n b -
        wave (2 * Real.pi / T) k n j *
        cellFourier.symm (cellVector hT hp (fun i => (hc i).continuous)) n l) := by
    rw [cellCoefficient_sub hT ((hp b).covD k a) ((hp l).covD k j)
      (Bloch.contDiff_covD k a (hc b)).continuous (Bloch.contDiff_covD k j (hc l)).continuous n,
      cellCoefficient_covD hT (hp b) (hc b) k a n, cellCoefficient_covD hT (hp l) (hc l) k j n,
      cellFourier_symm_cellVector hT hp (fun i => (hc i).continuous) n b,
      cellFourier_symm_cellVector hT hp (fun i => (hc i).continuous) n l]
    ring
  apply PiLp.ext
  intro i
  rw [cellFourier_symm_cellVector]
  fin_cases i
  · exact hcoef 1 2 2 1
  · exact hcoef 2 0 0 2
  · exact hcoef 0 1 1 0

/-- Remove the physical Bloch phase component by component. -/
def periodicGauge (k : Wave) (F : Bloch.VectorField) : Bloch.VectorField :=
  fun i => Bloch.ungauge k (F i)

theorem periodicGauge_periodic {T : ℝ} {k : Wave} {F : Bloch.VectorField}
    (hp : ∀ i, Bloch.Quasiperiodic T k (F i)) (i : Axis) :
    Bloch.Periodic T (periodicGauge k F i) := by
  apply (Bloch.quasiperiodic_gauge_iff T k _).mp
  simpa [periodicGauge] using hp i

theorem periodicGauge_contDiff {k : Wave} {F : Bloch.VectorField}
    (hc : ∀ i, ContDiff ℝ 2 (F i)) (i : Axis) : ContDiff ℝ 2 (periodicGauge k F i) := by
  simpa only [periodicGauge, Bloch.ungauge, div_eq_mul_inv] using
    (hc i).mul ((Bloch.contDiff_phase k).inv (Bloch.phase_ne_zero k))

theorem periodicGauge_curl {k : Wave} {F : Bloch.VectorField}
    (hc : ∀ i, ContDiff ℝ 2 (F i)) :
    periodicGauge k (Bloch.curl F) = Bloch.covCurl k (periodicGauge k F) := by
  have hF : Bloch.vectorGauge k (periodicGauge k F) = F := by
    funext i
    exact Bloch.gauge_ungauge k (F i)
  rw [← hF, Bloch.curl_gauge k (fun i =>
    (periodicGauge_contDiff hc i).differentiable (by norm_num)), hF]
  funext i
  exact Bloch.ungauge_gauge k _

end Maxwell.Fiber
