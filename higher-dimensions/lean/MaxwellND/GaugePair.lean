import MaxwellND.GaugeTransfer
import MaxwellND.CutoffProduct
import MaxwellND.Collar

/-! Construct actual momentum-zero quasimodes with phase-reset cutoff. -/

noncomputable section
namespace MaxwellND.Cell

open MeasureTheory
open scoped ContDiff BigOperators

local instance gaugePairCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {n : ℕ} {ι : Type*} [Fintype ι]

private theorem norm_eq_of_reset_phase (k : Symbol.Wavevector n) (u v : Coefficients n ι)
    (h : ∀ᵐ x ∂volume, cellFourier n ι u x = unitCellPhase k x • cellFourier n ι v x) :
    ‖u‖ = ‖v‖ := by
  rw [← (cellFourier n ι).norm_map u, ← (cellFourier n ι).norm_map v]
  have hnorm : ∀ᵐ x ∂volume, ‖cellFourier n ι u x‖ = ‖cellFourier n ι v x‖ := by
    filter_upwards [h] with x hx
    rw [hx,norm_smul,norm_unitCellPhase,one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hnorm.mono fun _ e => e.le))
    (Lp.norm_le_norm_of_ae_le (hnorm.mono fun _ e => e.ge))

theorem smoothComplexMultiplier_ae {χ : Symbol.Wavevector n → ℂ}
    (hp : Floquet.Periodic 1 χ) (hc : ContDiff ℝ 2 χ) (u : Coefficients n ι) :
    ∀ᵐ x ∂volume, cellFourier n ι (smoothComplexMultiplier hp hc.continuous u) x =
      Smooth.descendCell one_ne_zero hp hc.continuous x • cellFourier n ι u x :=
  continuousFourierMultiplier_ae _ u

theorem smoothComplexMultiplier_commutes {χ : Symbol.Wavevector n → ℂ}
    (hp : Floquet.Periodic 1 χ) (hc : ContDiff ℝ 2 χ) {a : Torus n → ℝ}
    (ha : AEMeasurable a volume) {M : ℝ} (hM : ∀ᵐ x ∂volume, |a x| ≤ M) (E : Electric n) :
    smoothComplexMultiplier hp hc.continuous (scalarMaterial a ha hM E) =
      scalarMaterial a ha hM (smoothComplexMultiplier hp hc.continuous E) := by
  apply (cellFourier n (Fin n)).injective
  apply Lp.ext
  filter_upwards [smoothComplexMultiplier_ae hp hc (scalarMaterial a ha hM E),
    scalarMaterial_ae a ha hM E,
    scalarMaterial_ae a ha hM (smoothComplexMultiplier hp hc.continuous E),
    smoothComplexMultiplier_ae hp hc E] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,smul_comm]

theorem norm_resetMultiplier (k : Symbol.Wavevector n) {χ : Symbol.Wavevector n → ℂ}
    {r : ℝ} (hr : 0 < r) (hχ : ContDiff ℝ 2 χ) (hp : Floquet.Periodic 1 χ)
    (hc : ∀ x i (m : ℤ), |x i - (m : ℝ)| < r → χ x = 0) (u : Coefficients n ι) :
    ‖smoothComplexMultiplier (resetMask_periodic k hp) (resetMask_smooth k hr hχ hc).continuous u‖ =
      ‖smoothComplexMultiplier hp hχ.continuous u‖ := by
  apply norm_eq_of_reset_phase k
  filter_upwards [smoothComplexMultiplier_ae (resetMask_periodic k hp)
      (resetMask_smooth k hr hχ hc) u, smoothComplexMultiplier_ae hp hχ u]
    with x h₁ h₂
  rw [h₁,h₂,descend_resetMask k hr hχ hp hc,mul_smul]

theorem derivativeMask_reset (k : Symbol.Wavevector n) {χ : Symbol.Wavevector n → ℂ}
    {r : ℝ} (hr : 0 < r) (hχ : ContDiff ℝ 2 χ) (hp : Floquet.Periodic 1 χ)
    (hc : ∀ x i (m : ℤ), |x i - (m : ℝ)| < r → χ x = 0) (j : Fin n) (q : Torus n) :
    derivativeMask (-k) (resetMask_periodic k hp) (resetMask_smooth k hr hχ hc) j q =
      unitCellPhase k q * derivativeMask 0 hp hχ j q := by
  unfold derivativeMask
  rw [descend_covD_resetMask k hr hχ hp hc]
  congr 1
  obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective (d := n) (show (1:ℝ) ≠ 0 from one_ne_zero) q
  rw [Smooth.descendCell_projection,Smooth.descendCell_projection]
  simp [Floquet.covD]

theorem norm_resetExteriorCommutator (k : Symbol.Wavevector n) {χ : Symbol.Wavevector n → ℂ}
    {r : ℝ} (hr : 0 < r) (hχ : ContDiff ℝ 2 χ) (hp : Floquet.Periodic 1 χ)
    (hc : ∀ x i (m : ℤ), |x i - (m : ℝ)| < r → χ x = 0) (u : Electric n) :
    ‖smoothExteriorCommutator (-k) (resetMask_periodic k hp) (resetMask_smooth k hr hχ hc) u‖ =
      ‖smoothExteriorCommutator 0 hp hχ u‖ := by
  apply norm_eq_of_reset_phase k
  filter_upwards [smoothExteriorCommutator_ae (-k) (resetMask_periodic k hp)
      (resetMask_smooth k hr hχ hc) u, smoothExteriorCommutator_ae 0 hp hχ u]
    with x h₁ h₂
  rw [h₁,h₂,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [derivativeMask_reset k hr hχ hp hc,mul_smul]

theorem norm_resetCodifferentialCommutator (k : Symbol.Wavevector n) {χ : Symbol.Wavevector n → ℂ}
    {r : ℝ} (hr : 0 < r) (hχ : ContDiff ℝ 2 χ) (hp : Floquet.Periodic 1 χ)
    (hc : ∀ x i (m : ℤ), |x i - (m : ℝ)| < r → χ x = 0) (u : Magnetic n) :
    ‖smoothCodifferentialCommutator (-k) (resetMask_periodic k hp) (resetMask_smooth k hr hχ hc) u‖ =
      ‖smoothCodifferentialCommutator 0 hp hχ u‖ := by
  apply norm_eq_of_reset_phase k
  filter_upwards [smoothCodifferentialCommutator_ae (-k) (resetMask_periodic k hp)
      (resetMask_smooth k hr hχ hc) u, smoothCodifferentialCommutator_ae 0 hp hχ u]
    with x h₁ h₂
  rw [h₁,h₂,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [derivativeMask_reset k hr hχ hp hc,mul_smul]


/-- The actual unitary phase multiplier on the two coefficient spaces. -/
def unitaryPhaseMultiplier (k : Symbol.Wavevector n) : UnitaryCellPhase n := by
  let a := unitCellPhase k
  have ha : AEMeasurable a volume := (measurable_unitCellPhase k).aemeasurable
  have hb : ∀ᵐ x ∂volume, ‖a x‖ ≤ (1:ℝ) := ae_of_all _ fun x => (norm_unitCellPhase k x).le
  exact ⟨a,complexFourierMultiplier a ha hb,complexFourierMultiplier a ha hb,
    ae_of_all _ (norm_unitCellPhase k),complexFourierMultiplier_ae a ha hb,
    complexFourierMultiplier_ae a ha hb⟩


/-- The true momentum-zero pair produced by an interior phase-reset cutoff.
Its magnetic field is alternating. Its field norms and the two defect norms
are the norms of the corresponding unphased interior cutoffs. -/
theorem reset_exact_frequencyPair {a : Torus n → ℝ}
    (ha : AEMeasurable a volume) {M : ℝ} (hM : ∀ᵐ x ∂volume, |a x| ≤ M)
    {k : Symbol.Wavevector n} {χ : Symbol.Wavevector n → ℂ}
    {r : ℝ} (hr : 0 < r) (hχ : ContDiff ℝ 2 χ) (hp : Floquet.Periodic 1 χ)
    (hc : ∀ x i (m : ℤ), |x i - (m : ℝ)| < r → χ x = 0)
    {freq : ℝ} (hfreq : freq ≠ 0) {B : Magnetic n} {E : Electric n}
    (hpair : FrequencyPair k (scalarMaterial a ha hM) freq B E) :
    ∃ (U : Magnetic n) (V : Electric n) (F : Magnetic n) (D : Electric n),
      (∀ m, Alternating (U m)) ∧ Exterior 0 V F ∧ Codifferential 0 U D ∧
      ‖U‖ = ‖smoothComplexMultiplier hp hχ.continuous B‖ ∧
      ‖V‖ = ‖smoothComplexMultiplier hp hχ.continuous E‖ ∧
      ‖F - (freq:ℂ) • U‖ = ‖smoothExteriorCommutator 0 hp hχ E‖ ∧
      ‖D - (freq:ℂ) • scalarMaterial a ha hM V‖ = ‖smoothCodifferentialCommutator 0 hp hχ B‖ := by
  let hp' := resetMask_periodic k hp
  let hχ' := resetMask_smooth k hr hχ hc
  let U : Magnetic n := smoothComplexMultiplier hp' hχ'.continuous B
  let V : Electric n := smoothComplexMultiplier hp' hχ'.continuous E
  let f := smoothExteriorCommutator (-k) hp' hχ' E
  let g := smoothCodifferentialCommutator (-k) hp' hχ' B
  have he := smooth_cutoff_exterior k 0 hp' hχ' hpair.1
  rw [zero_sub, map_smul] at he
  have hb := smooth_cutoff_codifferential k 0 hp' hχ' hpair.2
  rw [zero_sub, map_smul, smoothComplexMultiplier_commutes hp' hχ' ha hM E] at hb
  have hAlt := alternating_of_scalar_action (hpair.alternating hfreq) (smoothComplexMultiplier_ae hp' hχ' B)
  refine ⟨U,V,(freq:ℂ) • U + f,(freq:ℂ) • scalarMaterial a ha hM V + g,hAlt,he,hb,?_,?_,?_,?_⟩
  · exact norm_resetMultiplier k hr hχ hp hc B
  · exact norm_resetMultiplier k hr hχ hp hc E
  · rw [add_sub_cancel_left]
    exact norm_resetExteriorCommutator k hr hχ hp hc E
  · rw [add_sub_cancel_left]
    exact norm_resetCodifferentialCommutator k hr hχ hp hc B


theorem complement_periodic {ψ : Symbol.Wavevector n → ℂ}
    (hp : Floquet.Periodic 1 ψ) : Floquet.Periodic 1 (fun x => 1 - ψ x) := by
  intro m x
  change 1 - ψ (x + Floquet.latticeVector 1 m) = 1 - ψ x
  rw [hp m x]

theorem complement_smooth {ψ : Symbol.Wavevector n → ℂ}
    (hc : ContDiff ℝ 2 ψ) : ContDiff ℝ 2 (fun x => 1 - ψ x) := contDiff_const.sub hc

theorem smoothComplexMultiplier_complement {ψ : Symbol.Wavevector n → ℂ}
    (hp : Floquet.Periodic 1 ψ) (hc : ContDiff ℝ 2 ψ) (u : Coefficients n ι) :
    smoothComplexMultiplier (complement_periodic hp) (complement_smooth hc).continuous u =
      u - smoothComplexMultiplier hp hc.continuous u := by
  let F := cellFourier n ι
  apply F.injective
  rw [map_sub]
  apply Lp.ext
  filter_upwards [smoothComplexMultiplier_ae (complement_periodic hp) (complement_smooth hc) u,
    smoothComplexMultiplier_ae hp hc u,
    Lp.coeFn_sub (F u) (F (smoothComplexMultiplier hp hc.continuous u))] with q h₁ h₂ h₃
  rw [h₁,h₃,Pi.sub_apply,h₂]
  obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective (d := n) (show (1:ℝ) ≠ 0 from one_ne_zero) q
  rw [Smooth.descendCell_projection,Smooth.descendCell_projection,sub_smul,one_smul]

theorem derivativeMask_complement_zero {ψ : Symbol.Wavevector n → ℂ}
    (hp : Floquet.Periodic 1 ψ) (hc : ContDiff ℝ 2 ψ) (i : Fin n) (q : Torus n) :
    derivativeMask 0 (complement_periodic hp) (complement_smooth hc) i q =
      -derivativeMask 0 hp hc i q := by
  obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective (d := n) (show (1:ℝ) ≠ 0 from one_ne_zero) q
  unfold derivativeMask
  rw [Smooth.descendCell_projection,Smooth.descendCell_projection]
  have hψ := (hc.differentiable (by norm_num)) x
  simp only [Floquet.covD,Pi.zero_apply,Complex.ofReal_zero,mul_zero,zero_mul,add_zero]
  unfold Floquet.partialD
  change (fderiv ℝ ((fun _ : Space n => (1:ℂ)) - ψ) x) (Floquet.axisVector i) =
    -(fderiv ℝ ψ x) (Floquet.axisVector i)
  rw [fderiv_sub (differentiableAt_const _) hψ]
  simp

theorem smoothExteriorCommutator_complement {ψ : Symbol.Wavevector n → ℂ}
    (hp : Floquet.Periodic 1 ψ) (hc : ContDiff ℝ 2 ψ) (u : Electric n) :
    smoothExteriorCommutator 0 (complement_periodic hp) (complement_smooth hc) u =
      -smoothExteriorCommutator 0 hp hc u := by
  let F := cellFourier n (Fin n × Fin n)
  apply F.injective
  rw [map_neg]
  apply Lp.ext
  filter_upwards [smoothExteriorCommutator_ae 0 (complement_periodic hp) (complement_smooth hc) u,
    smoothExteriorCommutator_ae 0 hp hc u,
    Lp.coeFn_neg (F (smoothExteriorCommutator 0 hp hc u))] with q h₁ h₂ h₃
  rw [h₁,h₃,Pi.neg_apply,h₂,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [derivativeMask_complement_zero hp hc,neg_smul]

theorem smoothCodifferentialCommutator_complement {ψ : Symbol.Wavevector n → ℂ}
    (hp : Floquet.Periodic 1 ψ) (hc : ContDiff ℝ 2 ψ) (u : Magnetic n) :
    smoothCodifferentialCommutator 0 (complement_periodic hp) (complement_smooth hc) u =
      -smoothCodifferentialCommutator 0 hp hc u := by
  let F := cellFourier n (Fin n)
  apply F.injective
  rw [map_neg]
  apply Lp.ext
  filter_upwards [smoothCodifferentialCommutator_ae 0 (complement_periodic hp) (complement_smooth hc) u,
    smoothCodifferentialCommutator_ae 0 hp hc u,
    Lp.coeFn_neg (F (smoothCodifferentialCommutator 0 hp hc u))] with q h₁ h₂ h₃
  rw [h₁,h₃,Pi.neg_apply,h₂,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [derivativeMask_complement_zero hp hc,neg_smul]


/-- Transfer the two localization bounds to an actual periodic quasimode.
The localized magnetic norm is preserved individually, not just the pair norm. -/
theorem periodic_quasimode_from_collar_bounds {a : Torus n → ℝ}
    (ha : AEMeasurable a volume) {M : ℝ} (hM : ∀ᵐ x ∂volume, |a x| ≤ M)
    {k : Symbol.Wavevector n} {ψ : Symbol.Wavevector n → ℂ}
    {r : ℝ} (hr : 0 < r) (hψ : ContDiff ℝ 2 ψ) (hp : Floquet.Periodic 1 ψ)
    (hface : ∀ x i (m : ℤ), |x i - (m : ℝ)| < r → ψ x = 1)
    {freq : ℝ} (hfreq : freq ≠ 0) {B : Magnetic n} {E : Electric n}
    (hpair : FrequencyPair k (scalarMaterial a ha hM) freq B E) {η ρ : ℝ}
    (hloss : ‖smoothComplexMultiplier hp hψ.continuous B‖ ≤ η)
    (hdefect : ‖smoothExteriorCommutator 0 hp hψ E‖ +
      ‖smoothCodifferentialCommutator 0 hp hψ B‖ ≤ ρ) :
    ∃ (U : Magnetic n) (V : Electric n) (F : Magnetic n) (D : Electric n),
      (∀ j, Alternating (U j)) ∧ Exterior 0 V F ∧ Codifferential 0 U D ∧
      ‖B‖ - η ≤ ‖U‖ ∧
      ‖F - (freq:ℂ) • U‖ + ‖D - (freq:ℂ) • scalarMaterial a ha hM V‖ ≤ ρ := by
  have hzero : ∀ x i (m : ℤ), |x i - (m : ℝ)| < r → (1:ℂ) - ψ x = 0 :=
    fun x i m h => sub_eq_zero.mpr (hface x i m h).symm
  obtain ⟨U,V,F,D,hU,hF,hD,hmag,_,hf,hg⟩ := reset_exact_frequencyPair ha hM hr
    (complement_smooth hψ) (complement_periodic hp) hzero hfreq hpair
  rw [smoothComplexMultiplier_complement hp hψ] at hmag
  rw [smoothExteriorCommutator_complement hp hψ,norm_neg] at hf
  rw [smoothCodifferentialCommutator_complement hp hψ,norm_neg] at hg
  refine ⟨U,V,F,D,hU,hF,hD,?_,?_⟩
  · have ht := norm_add_le (B-smoothComplexMultiplier hp hψ.continuous B)
      (smoothComplexMultiplier hp hψ.continuous B)
    rw [sub_add_cancel, ← hmag] at ht
    linarith
  · rwa [hf,hg]

end MaxwellND.Cell
