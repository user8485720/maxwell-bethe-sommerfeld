import MaxwellND.FloquetExclusion
import MaxwellND.CellProfiles

/-! Haar normalization and the physical Bloch-pair estimate. -/

noncomputable section
namespace MaxwellND.Floquet

open Set MeasureTheory MaxwellND.Cell
open scoped ENNReal NNReal ContDiff BoundedContinuousFunction

variable {n : ℕ}

local instance cellMassCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance cellMassCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open MaxwellND.Smooth (cellProjection descendCell descendCell_projection cellProjection_surjective)

private theorem measurable_cellProjection (T : ℝ) : Measurable (cellProjection (d := n) T) :=
  (continuous_pi fun i => QuotientAddGroup.continuous_mk.comp
    ((continuous_apply i : Continuous fun x : Space n => x i).div_const T)).measurable

private def unitProjection (x : Space n) : BrillouinTorus n :=
  fun i => (x i : UnitAddCircle)

private theorem cell_zero_eq_box {T : ℝ} (hT : 0 < T) :
    cellAt (dim := n) T 0 = Set.univ.pi (fun _ : Fin n => Set.Ico 0 T) := by
  ext x
  simpa only [Set.mem_univ_pi, Set.mem_Ico] using mem_cell_zero_iff hT x

private theorem unitProjection_preserving :
    MeasurePreserving unitProjection
      ((volume : Measure (Space n)).restrict (cellAt 1 0)) volume := by
  have hc : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      ((volume : Measure ℝ).restrict (Set.Ico 0 1)) volume := by
    have h := @AddCircle.measurePreserving_mk 1 (by infer_instance) 0
    simpa only [zero_add, restrict_Ico_eq_restrict_Ioc, AddCircle.volume_eq_smul_haarAddCircle,
      ENNReal.ofReal_one, one_smul] using h
  rw [cell_zero_eq_box (by norm_num : (0 : ℝ) < 1)]
  change MeasurePreserving unitProjection
    ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict _) _
  rw [Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ (fun _ : Fin n => hc)

/-- Reduction modulo the cell lattice sends physical Lebesgue measure to normalized Haar
with total mass equal to the volume of the physical cell. -/
theorem map_cellProjection {T : ℝ} (hT : 0 < T) :
    Measure.map (cellProjection T) ((volume : Measure (Space n)).restrict (cellAt T 0)) =
      ENNReal.ofReal (T ^ n) • (volume : Measure (BrillouinTorus n)) := by
  let scale : Space n → Space n := fun x => T⁻¹ • x
  have hs : Measurable scale := measurable_const_smul _
  have hpre : scale ⁻¹' cellAt 1 0 = cellAt T 0 := by
    ext x
    change scale x ∈ cellAt 1 0 ↔ x ∈ cellAt T 0
    rw [mem_cell_zero_iff (by norm_num : (0 : ℝ) < 1), mem_cell_zero_iff hT]
    simp only [scale, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hT,
      div_lt_iff₀ hT, zero_mul, one_mul]
  have hscale :
      Measure.map scale ((volume : Measure (Space n)).restrict (cellAt T 0)) =
        ENNReal.ofReal (T ^ n) • (volume : Measure (Space n)).restrict (cellAt 1 0) := by
    rw [← hpre, ← Measure.restrict_map hs (measurableSet_cellAt 1 0)]
    change (Measure.map (T⁻¹ • ·) (volume : Measure (Space n))).restrict _ = _
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hT.ne'), Measure.restrict_smul]
    simp [Space, Module.finrank_fintype_fun_eq_card, inv_pow,
      abs_of_pos (pow_pos hT n)]
  have hcomp : cellProjection T = unitProjection ∘ scale := by
    funext x i
    simp [cellProjection, unitProjection, scale, div_eq_inv_mul]
  rw [hcomp, ← Measure.map_map unitProjection_preserving.measurable hs, hscale,
    Measure.map_smul, unitProjection_preserving.map_eq]


variable {ι : Type*} [Fintype ι]

/-- The normalized torus Fourier coefficients of a physical periodic field. -/
def periodicCoefficients {T : ℝ} (hT : T ≠ 0) {F : ι → ScalarField n}
    (hp : ∀ i, Periodic T (F i)) (hc : ∀ i, Continuous (F i)) : Coefficients n ι :=
  continuousCoefficients (fun i => descendCell hT (hp i) (hc i))

private theorem ofReal_torus_norm_sq (u : TorusField n ι) :
    ENNReal.ofReal (‖u‖ ^ 2) = ∫⁻ q, ENNReal.ofReal (‖u q‖ ^ 2) := by
  rw [cellTorus_norm_sq u]
  exact ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp (Lp.memLp u))
    (.of_forall fun _ => sq_nonneg _)

/-- Physical squared norm is normalized squared norm times the physical cell volume. -/
theorem cellMass_periodicCoefficients {T : ℝ} (hT : 0 < T) {F : ι → ScalarField n}
    (hp : ∀ i, Periodic T (F i)) (hc : ∀ i, Continuous (F i)) :
    cellMass T F = ENNReal.ofReal (T ^ n) *
      ENNReal.ofReal (‖periodicCoefficients hT.ne' hp hc‖ ^ 2) := by
  let V (i : ι) := descendCell hT.ne' (hp i) (hc i)
  let g (i : ι) (q : BrillouinTorus n) := ENNReal.ofReal (‖V i q‖ ^ 2)
  have hg (i : ι) : Measurable (g i) := ((V i).continuous.norm.pow 2).measurable.ennreal_ofReal
  have hpush (i : ι) : (∫⁻ x in cellAt T 0, ENNReal.ofReal (‖F i x‖ ^ 2)) =
      ENNReal.ofReal (T ^ n) * ∫⁻ q, g i q := by
    calc
      _ = ∫⁻ x in cellAt T 0, g i (cellProjection T x) := by simp only [g, V, descendCell_projection]
      _ = ∫⁻ q, g i q ∂Measure.map (cellProjection T) (volume.restrict (cellAt T 0)) :=
        (lintegral_map (hg i) (measurable_cellProjection (n := n) T)).symm
      _ = _ := by rw [map_cellProjection hT, lintegral_smul_measure, smul_eq_mul]
  have hvalue : ENNReal.ofReal (‖periodicCoefficients hT.ne' hp hc‖ ^ 2) =
      ∑ i, ∫⁻ q, g i q := by
    rw [← (cellFourier n ι).norm_map, ofReal_torus_norm_sq, ← lintegral_finset_sum _ (fun i _ => hg i)]
    apply lintegral_congr_ae
    filter_upwards [continuousCoefficients_ae V] with q hq
    change ENNReal.ofReal (‖cellFourier n ι (continuousCoefficients V) q‖ ^ 2) = _
    rw [hq, PiLp.norm_sq_eq_of_L2]
    exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)
  simp only [cellMass, hpush, hvalue, Finset.mul_sum]

/-- Removing the unit-modulus Bloch phase leaves each physical squared norm unchanged. -/
@[simp] theorem cellMass_ungauge (T : ℝ) (k : Space n) (F : ι → ScalarField n) :
    cellMass T (fun i => ungauge k (F i)) = cellMass T F := by
  simp [cellMass, ungauge]


@[simp] theorem periodicCoefficients_apply {T : ℝ} (hT : T ≠ 0) {F : ι → ScalarField n}
    (hp : ∀ i, Periodic T (F i)) (hc : ∀ i, Continuous (F i)) (m : Lattice n) (i : ι) :
    periodicCoefficients hT hp hc m i = Smooth.cellCoefficient hT (hp i) (hc i) m :=
  continuousCoefficients_apply _ _ _

private theorem sub_periodic {T : ℝ} {f g : ScalarField n}
    (hf : Periodic T f) (hg : Periodic T g) : Periodic T (f - g) :=
  fun m x => by simp only [Pi.sub_apply, hf m x, hg m x]

private theorem mul_periodic {T : ℝ} {f g : ScalarField n}
    (hf : Periodic T f) (hg : Periodic T g) : Periodic T (f * g) :=
  fun m x => by simp only [Pi.mul_apply, hf m x, hg m x]

private theorem smul_periodic {T : ℝ} (a : ℂ) {f : ScalarField n}
    (hf : Periodic T f) : Periodic T (fun x => a * f x) :=
  fun m x => congrArg (a * ·) (hf m x)

private theorem periodicCoefficients_sub {T : ℝ} (hT : T ≠ 0) {F G : ι → ScalarField n}
    (hpF : ∀ i, Periodic T (F i)) (hcF : ∀ i, Continuous (F i))
    (hpG : ∀ i, Periodic T (G i)) (hcG : ∀ i, Continuous (G i)) :
    periodicCoefficients (F := fun i => F i - G i) hT
      (fun i => sub_periodic (hpF i) (hpG i)) (fun i => (hcF i).sub (hcG i)) =
      periodicCoefficients hT hpF hcF - periodicCoefficients hT hpG hcG := by
  let f i := descendCell hT (hpF i) (hcF i)
  let g i := descendCell hT (hpG i) (hcG i)
  let h i := descendCell hT (sub_periodic (hpF i) (hpG i)) ((hcF i).sub (hcG i))
  apply (cellFourier n ι).injective
  change cellFourier n ι (continuousCoefficients h) =
    cellFourier n ι (continuousCoefficients f - continuousCoefficients g)
  rw [map_sub]
  apply Lp.ext
  filter_upwards [continuousCoefficients_ae h, continuousCoefficients_ae f, continuousCoefficients_ae g,
    Lp.coeFn_sub (cellFourier n ι (continuousCoefficients f)) (cellFourier n ι (continuousCoefficients g))]
    with q hh hf hg hsub
  change (cellFourier n ι (continuousCoefficients f) -
      cellFourier n ι (continuousCoefficients g) : TorusField n ι) q =
      cellFourier n ι (continuousCoefficients f) q -
      cellFourier n ι (continuousCoefficients g) q at hsub
  rw [hh, hsub, hf, hg]
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  apply PiLp.ext
  intro i
  change h i (cellProjection T x) = f i (cellProjection T x) - g i (cellProjection T x)
  simp only [h, f, g, descendCell_projection, Pi.sub_apply]

theorem periodicCoefficients_smul {T : ℝ} (hT : T ≠ 0) (a : ℂ) {F : ι → ScalarField n}
    (hp : ∀ i, Periodic T (F i)) (hc : ∀ i, Continuous (F i)) :
    periodicCoefficients (F := fun i x => a * F i x) hT
      (fun i => smul_periodic a (hp i)) (fun i => continuous_const.mul (hc i)) =
      a • periodicCoefficients hT hp hc := by
  let f i := descendCell hT (hp i) (hc i)
  let g i := descendCell hT (smul_periodic a (hp i)) (continuous_const.mul (hc i))
  apply (cellFourier n ι).injective
  change cellFourier n ι (continuousCoefficients g) =
    cellFourier n ι (a • continuousCoefficients f)
  rw [map_smul]
  apply Lp.ext
  filter_upwards [continuousCoefficients_ae g, continuousCoefficients_ae f,
    Lp.coeFn_smul a (cellFourier n ι (continuousCoefficients f))] with q hg hf hsmul
  change (a • cellFourier n ι (continuousCoefficients f) : TorusField n ι) q =
      a • cellFourier n ι (continuousCoefficients f) q at hsmul
  rw [hg, hsmul, hf]
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  apply PiLp.ext
  intro i
  change g i (cellProjection T x) = a * f i (cellProjection T x)
  simp only [g, f, descendCell_projection]

private theorem periodicCoefficients_material_mul {T : ℝ} (hT : T ≠ 0)
    (ε : Space n →ᵇ ℝ) (hpε : Periodic T (fun x => (ε x : ℂ)))
    (a : Torus n → ℝ) (ha : AEMeasurable a volume) {M : ℝ}
    (hM : ∀ᵐ q ∂volume, |a q| ≤ M) (hphysical : ∀ x, a (cellProjection T x) = ε x)
    {G : Fin n → ScalarField n} (hpG : ∀ i, Periodic T (G i)) (hcG : ∀ i, Continuous (G i)) :
    periodicCoefficients (F := fun i x => (ε x : ℂ) * G i x) hT
      (fun i => mul_periodic hpε (hpG i))
      (fun i => (Complex.continuous_ofReal.comp ε.continuous).mul (hcG i)) =
      scalarMaterial a ha hM (periodicCoefficients hT hpG hcG) := by
  let g i := descendCell hT (hpG i) (hcG i)
  let f i := descendCell hT (mul_periodic hpε (hpG i))
    ((Complex.continuous_ofReal.comp ε.continuous).mul (hcG i))
  apply (cellFourier n (Fin n)).injective
  change cellFourier n (Fin n) (continuousCoefficients f) =
    cellFourier n (Fin n) (scalarMaterial a ha hM (continuousCoefficients g))
  apply Lp.ext
  filter_upwards [continuousCoefficients_ae f, continuousCoefficients_ae g,
    scalarMaterial_ae a ha hM (continuousCoefficients g)] with q hf hg hm
  rw [hf, hm, hg]
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  apply PiLp.ext
  intro i
  change f i (cellProjection T x) = (a (cellProjection T x) : ℂ) * g i (cellProjection T x)
  simp only [f, g, descendCell_projection, hphysical, Pi.mul_apply]


private theorem periodic_ungauge {T : ℝ} {k : Space n} {f : ScalarField n}
    (h : Quasiperiodic T k f) : Periodic T (ungauge k f) :=
  (quasiperiodic_gauge_iff T k _).mp (by simpa only [gauge_ungauge] using h)

private theorem smooth_ungauge (k : Space n) {f : ScalarField n}
    (h : ContDiff ℝ 2 f) : ContDiff ℝ 2 (ungauge k f) := by
  simpa only [ungauge, div_eq_mul_inv] using
    h.mul ((Smooth.contDiff_phase k).inv (phase_ne_zero k))

private theorem ungauge_partialD_eq (k : Space n) (j : Fin n) {f : ScalarField n}
    (h : ContDiff ℝ 2 (ungauge k f)) :
    ungauge k (partialD j f) = covD k j (ungauge k f) := by
  have hd := partialD_gauge k j (h.differentiable (by norm_num))
  rw [gauge_ungauge] at hd
  rw [hd, ungauge_gauge]

theorem exterior_of_periodicCoefficients (k : Space n) {E : Fin n → ScalarField n}
    (hp : ∀ i, Periodic 1 (E i)) (hc : ∀ i, ContDiff ℝ 2 (E i)) :
    Cell.Exterior k (periodicCoefficients one_ne_zero hp (fun i => (hc i).continuous))
      (periodicCoefficients (F := fun ij : Fin n × Fin n =>
        covD k ij.1 (E ij.2) - covD k ij.2 (E ij.1)) one_ne_zero
        (fun ij => sub_periodic ((hp ij.2).covD k ij.1) ((hp ij.1).covD k ij.2))
        (fun ij => ((Smooth.contDiff_covD k ij.1 (hc ij.2)).continuous).sub
          (Smooth.contDiff_covD k ij.2 (hc ij.1)).continuous)) := by
  intro m
  apply PiLp.ext
  rintro ⟨i,j⟩
  rw [periodicCoefficients_sub one_ne_zero
    (fun ij : Fin n × Fin n => (hp ij.2).covD k ij.1)
    (fun ij => (Smooth.contDiff_covD k ij.1 (hc ij.2)).continuous)
    (fun ij : Fin n × Fin n => (hp ij.1).covD k ij.2)
    (fun ij => (Smooth.contDiff_covD k ij.2 (hc ij.1)).continuous),
    lp.coeFn_sub, Pi.sub_apply, PiLp.sub_apply]
  change Complex.I * ((Cell.wave k m i : ℂ) * _ - (Cell.wave k m j : ℂ) * _) = _
  simp only [periodicCoefficients_apply]
  rw [Smooth.cellCoefficient_covD one_ne_zero (hp j) (hc j) k i m,
    Smooth.cellCoefficient_covD one_ne_zero (hp i) (hc i) k j m]
  simp only [Smooth.wave, Cell.wave, div_one]
  ring

private theorem phaseMass_pair (C : ℝ≥0) {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (h : a ≤ (C : ℝ) * (b + d)) :
    ENNReal.ofReal (a ^ 2) ≤ ((2 * C : ℝ≥0) : ℝ≥0∞) ^ 2 *
      (ENNReal.ofReal (b ^ 2) + ENNReal.ofReal (d ^ 2)) := by
  have hh : (b + d) ^ 2 ≤ 4 * (b ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (b - d), sq_nonneg b, sq_nonneg d]
  have hs : a ^ 2 ≤ ((2 : ℝ) * C) ^ 2 * (b ^ 2 + d ^ 2) := calc
    _ ≤ ((C : ℝ) * (b + d)) ^ 2 := (sq_le_sq₀ ha (mul_nonneg C.prop (add_nonneg hb hd))).mpr h
    _ = (C : ℝ) ^ 2 * (b + d) ^ 2 := mul_pow _ _ _
    _ ≤ (C : ℝ) ^ 2 * (4 * (b ^ 2 + d ^ 2)) :=
      mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = ((2 : ℝ) * C) ^ 2 * (b ^ 2 + d ^ 2) := by ring
  have he := ENNReal.ofReal_le_ofReal hs
  rw [ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at he
  have hC : ((2 : ℝ) * C) ^ 2 = (((2 * C : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) := by norm_cast
  rwa [hC, ENNReal.ofReal_coe_nnreal, ENNReal.coe_pow] at he


private theorem unit_mass_of_gauge (k : Space n) {U F : ι → ScalarField n}
    (hUF : (fun i => ungauge k (U i)) = F)
    (hp : ∀ i, Periodic 1 (F i)) (hc : ∀ i, Continuous (F i)) :
    cellMass 1 U = ENNReal.ofReal (‖periodicCoefficients one_ne_zero hp hc‖ ^ 2) := by
  rw [← cellMass_ungauge 1 k U, hUF,
    cellMass_periodicCoefficients (by norm_num : (0 : ℝ) < 1) hp hc]
  simp only [one_pow, ENNReal.ofReal_one, one_mul]

/-- A uniform Fourier estimate for alternating magnetic and electric cell graph pairs. -/
def FourierPairEstimate (A : Electric n →L[ℂ] Electric n) (z : ℝ) (C : ℝ≥0) : Prop :=
  ∀ k ∈ momentumBox 1, ∀ (B F : Magnetic n) (E D : Electric n),
    (∀ m, Alternating (B m)) → Cell.Codifferential k B D → Cell.Exterior k E F →
    ‖B‖ ≤ (C : ℝ) * (‖D - A E‖ + ‖F - (z : ℂ) • B‖)

/-- A graph estimate on actual Fourier cell pairs gives the corresponding
physical-cell estimate on smooth quasiperiodic pairs. The material must be the
pullback of the same bounded torus multiplier. -/
theorem uniformPairEstimate_of_cellPairEstimate
    (ε : Space n →ᵇ ℝ) (hpε : Periodic 1 (fun x => (ε x : ℂ)))
    (a : Torus n → ℝ) (ha : AEMeasurable a volume) {M : ℝ}
    (hM : ∀ᵐ q ∂volume, |a q| ≤ M) (hphysical : ∀ x, a (cellProjection 1 x) = ε x)
    (z : ℝ) (C : ℝ≥0)
    (hEstimate : FourierPairEstimate (scalarMaterial a ha hM) z C) :
    UniformPairEstimate 1 ε z (2 * C) := by
  intro k hk B E hAlt hBc hEc hBp hEp
  let B₀ (ij : Fin n × Fin n) := ungauge k (B ij)
  let E₀ (i : Fin n) := ungauge k (E i)
  have hB₀p (ij : Fin n × Fin n) : Periodic 1 (B₀ ij) := periodic_ungauge (hBp ij)
  have hE₀p (i : Fin n) : Periodic 1 (E₀ i) := periodic_ungauge (hEp i)
  have hB₀c (ij : Fin n × Fin n) : ContDiff ℝ 2 (B₀ ij) :=
    smooth_ungauge k ((hBc ij).of_le (WithTop.coe_le_coe.mpr le_top))
  have hE₀c (i : Fin n) : ContDiff ℝ 2 (E₀ i) :=
    smooth_ungauge k ((hEc i).of_le (WithTop.coe_le_coe.mpr le_top))
  let D₀ (j : Fin n) (x : Space n) := -∑ i, covD k i (B₀ (i,j)) x
  let F₀ (ij : Fin n × Fin n) := covD k ij.1 (E₀ ij.2) - covD k ij.2 (E₀ ij.1)
  have hD₀p : ∀ i, Periodic 1 (D₀ i) :=
    periodic_flux k (fun j l => hB₀p (j,l)) (fun j l => hB₀c (j,l))
  have hD₀c : ∀ i, Continuous (D₀ i) :=
    continuous_flux k (fun j l => hB₀c (j,l))
  have hF₀p (ij : Fin n × Fin n) : Periodic 1 (F₀ ij) :=
    sub_periodic ((hE₀p ij.2).covD k ij.1) ((hE₀p ij.1).covD k ij.2)
  have hF₀c (ij : Fin n × Fin n) : Continuous (F₀ ij) :=
    ((Smooth.contDiff_covD k ij.1 (hE₀c ij.2)).continuous).sub
      (Smooth.contDiff_covD k ij.2 (hE₀c ij.1)).continuous
  let b := periodicCoefficients one_ne_zero hB₀p (fun i => (hB₀c i).continuous)
  let e := periodicCoefficients one_ne_zero hE₀p (fun i => (hE₀c i).continuous)
  let d := periodicCoefficients one_ne_zero hD₀p hD₀c
  let f := periodicCoefficients one_ne_zero hF₀p hF₀c
  have hδ : Cell.Codifferential k b d :=
    codifferential_of_physical k (fun j l => hB₀p (j,l)) (fun j l => hB₀c (j,l))
  have hde : Cell.Exterior k e f := exterior_of_periodicCoefficients k hE₀p hE₀c
  have hbalt (m : Lattice n) : Alternating (b m) := by
    apply alternating_of_physical (S := fun j l => B₀ (j,l))
      (fun j l => hB₀p (j,l)) (fun j l => (hB₀c (j,l)).continuous)
    intro j l x
    simp only [B₀, ungauge, hAlt l j, Pi.neg_apply, neg_div]
  let u (j : Fin n) := D₀ j - (fun x => (ε x : ℂ)) * E₀ j
  let v (ij : Fin n × Fin n) := F₀ ij - fun x => (z : ℂ) * B₀ ij x
  have hup : ∀ j, Periodic 1 (u j) :=
    fun j => sub_periodic (hD₀p j) (mul_periodic hpε (hE₀p j))
  have huc : ∀ j, Continuous (u j) := fun j =>
    (hD₀c j).sub ((Complex.continuous_ofReal.comp ε.continuous).mul (hE₀c j).continuous)
  have hvp : ∀ ij, Periodic 1 (v ij) :=
    fun ij => sub_periodic (hF₀p ij) (smul_periodic (z : ℂ) (hB₀p ij))
  have hvc : ∀ ij, Continuous (v ij) := fun ij =>
    (hF₀c ij).sub (continuous_const.mul (hB₀c ij).continuous)
  have hδg (i : Fin n) (ij : Fin n × Fin n) (x : Space n) :
      partialD i (B ij) x / phase k x = covD k i (B₀ ij) x :=
    congrFun (ungauge_partialD_eq k i (hB₀c ij)) x
  have hdg (i j : Fin n) (x : Space n) :
      partialD i (E j) x / phase k x = covD k i (E₀ j) x :=
    congrFun (ungauge_partialD_eq k i (hE₀c j)) x
  have hu : (fun i => ungauge k (electricDefect (fun x => (ε x : ℂ)) B E i)) = u := by
    funext j x
    simp only [ungauge, electricDefect, codifferential, Pi.sub_apply, Pi.mul_apply,
      Pi.neg_apply, Finset.sum_apply]
    change (-(∑ i, partialD i (B (i,j)) x) - (ε x : ℂ) * E j x) / phase k x =
      -(∑ i, covD k i (B₀ (i,j)) x) - (ε x : ℂ) * (E j x / phase k x)
    rw [sub_div, neg_div, Finset.sum_div, mul_div_assoc]
    simp only [hδg]
  have hv : (fun i => ungauge k (magneticDefect z B E i)) = v := by
    funext ij x
    change ((partialD ij.1 (E ij.2) x - partialD ij.2 (E ij.1) x) -
      (z : ℂ) * B ij x) / phase k x =
      (covD k ij.1 (E₀ ij.2) x - covD k ij.2 (E₀ ij.1) x) -
        (z : ℂ) * (B ij x / phase k x)
    rw [sub_div, sub_div, mul_div_assoc, hdg, hdg]
  have hU : periodicCoefficients one_ne_zero hup huc = d - scalarMaterial a ha hM e := by
    rw [periodicCoefficients_sub one_ne_zero hD₀p hD₀c (fun i => mul_periodic hpε (hE₀p i))
      (fun i => (Complex.continuous_ofReal.comp ε.continuous).mul (hE₀c i).continuous),
      periodicCoefficients_material_mul one_ne_zero ε hpε a ha hM hphysical hE₀p
        (fun i => (hE₀c i).continuous)]
  have hV : periodicCoefficients one_ne_zero hvp hvc = f - (z : ℂ) • b := by
    rw [periodicCoefficients_sub one_ne_zero hF₀p hF₀c (fun i => smul_periodic (z : ℂ) (hB₀p i))
      (fun i => continuous_const.mul (hB₀c i).continuous),
      periodicCoefficients_smul one_ne_zero (z : ℂ) hB₀p (fun i => (hB₀c i).continuous)]
  rw [unit_mass_of_gauge k (rfl : (fun i => ungauge k (B i)) = B₀)
      hB₀p (fun i => (hB₀c i).continuous),
    unit_mass_of_gauge k hu hup huc, unit_mass_of_gauge k hv hvp hvc, hU, hV]
  exact phaseMass_pair C (norm_nonneg b) (norm_nonneg _) (norm_nonneg _)
    (hEstimate k hk b f e d hbalt hδ hde)

/-- Canonical unit-cell statement for the descended real material. -/
theorem uniformPairEstimate_of_physicalCellPairEstimate (ε : Space n →ᵇ ℝ)
    (hpε : Physical.LatticePeriodic 1 (ε : Space n → ℝ)) (z : ℝ) (C : ℝ≥0)
    (hEstimate : let a := realOnCell hpε ε.continuous
      FourierPairEstimate
        (scalarMaterial a a.continuous.aemeasurable (realOnCell_aeBound hpε ε.continuous))
        z C) : UniformPairEstimate 1 ε z (2 * C) :=
  uniformPairEstimate_of_cellPairEstimate ε (real_periodic_complex hpε) (realOnCell hpε ε.continuous)
    (realOnCell hpε ε.continuous).continuous.aemeasurable (realOnCell_aeBound hpε ε.continuous)
    (realOnCell_projection hpε ε.continuous) z C hEstimate


/-- A uniform estimate in the normalized unit cell implies the whole-space resolvent. -/
theorem realResolvent_of_physicalCellPairEstimate (ε : Space n →ᵇ ℝ)
    (hpε : Physical.LatticePeriodic 1 (ε : Space n → ℝ)) {m : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) (z : ℝ) (C : ℝ≥0)
    (hEstimate : let a := realOnCell hpε ε.continuous
      FourierPairEstimate
        (scalarMaterial a a.continuous.aemeasurable (realOnCell_aeBound hpε ε.continuous))
        z C) : RealResolvent ε z :=
  realResolvent_of_uniform_cell_estimate (by norm_num) ε hm hε (real_periodic_complex hpε)
    z (2 * C) (uniformPairEstimate_of_physicalCellPairEstimate ε hpε z C hEstimate)

end MaxwellND.Floquet
