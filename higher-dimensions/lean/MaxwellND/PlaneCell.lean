import MaxwellND.CellProfiles
/-! Moving Bloch correctors for the explicit scalar medium. -/

noncomputable section
namespace MaxwellND.Cell
open MeasureTheory Filter
open scoped BigOperators ContDiff Topology

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n : ℕ}

private theorem covD_const_mul (k : Physical.X n) (a : ℂ) {f : Physical.X n → ℂ}
    (j : Fin n) {x : Physical.X n} (hf : DifferentiableAt ℝ f x) :
    Physical.covD k (fun y => a * f y) j x = a * Physical.covD k f j x := by
  unfold Physical.covD
  rw [fderiv_const_mul hf]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem phase_plane_periodic (q : Lattice n) :
    Floquet.Periodic 1 (Physical.phase (Physical.planeMomentum 1 q)) :=
  Physical.plane_periodic one_ne_zero q

private theorem phase_plane_smooth (q : Lattice n) :
    ContDiff ℝ ∞ (Physical.phase (Physical.planeMomentum 1 q)) := by
  simpa only [phase_eq] using Smooth.contDiff_phase (n := ∞) (Physical.planeMomentum 1 q)

private theorem plane_mode_eq (q : Lattice n) (e : Fin n) :
    physicalCoefficients (F := fun l x =>
      Physical.phase (Physical.planeMomentum 1 q) x * (fastAxis e l : ℂ))
      (fun l m x => congrArg (fun z : ℂ => z * (fastAxis e l : ℂ)) (phase_plane_periodic q m x))
      (fun _ => (phase_plane_smooth q).continuous.mul continuous_const) =
      (lp.single 2 q (modeAxis e) : Electric n) := by
  apply Subtype.ext
  funext m
  apply PiLp.ext
  intro j
  rw [physicalCoefficients_apply]
  let χ := UnitAddTorus.mFourier q
  have hχ (x : Physical.X n) : χ (Smooth.cellProjection 1 x) =
      Physical.phase (Physical.planeMomentum 1 q) x := by
    have hmomentum : Smooth.wave (2*Real.pi/1) 0 q = Physical.planeMomentum 1 q := by
      funext i
      simp [Smooth.wave, Physical.planeMomentum]
    simpa only [χ, hmomentum, phase_eq] using Smooth.mFourier_cellProjection (d := n) 1 q x
  have hdesc : Smooth.descendCell one_ne_zero (f := fun x =>
        Physical.phase (Physical.planeMomentum 1 q) x * (fastAxis e j : ℂ))
      (fun m x => congrArg (fun z : ℂ => z * (fastAxis e j : ℂ)) (phase_plane_periodic q m x))
      ((phase_plane_smooth q).continuous.mul continuous_const) =
      (fastAxis e j : ℂ) • χ := by
    ext z
    obtain ⟨x, rfl⟩ := Smooth.cellProjection_surjective (d := n) (show (1:ℝ) ≠ 0 by norm_num) z
    simp [hχ, mul_comm]
  unfold Smooth.cellCoefficient
  rw [hdesc, ← fourierAt_apply, map_smul]
  have hb : fourierAt m χ = (lp.single 2 q (1 : ℂ) : ScalarCoefficients n) m := by
    unfold fourierAt
    dsimp
    have he : χ.toLp 2 volume ℂ = UnitAddTorus.mFourierBasis (d := Fin n) q := by
      rw [show UnitAddTorus.mFourierBasis (d := Fin n) q = UnitAddTorus.mFourierLp 2 q from
        congrFun UnitAddTorus.coe_mFourierBasis q]
    rw [he]
    exact congrArg (fun v : ScalarCoefficients n => v m)
      ((UnitAddTorus.mFourierBasis (d := Fin n)).repr_self q)
  rw [hb]
  by_cases h : m = q
  · subst m
    simp [modeAxis_apply]
  · simp [h]

private theorem norm_decay_of_div {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → E} {ι : ℕ → ℕ} (hι : Tendsto ι atTop atTop) {B : ℝ}
    (hB : ∀ j, ‖F j‖ ≤ B / ((ι j+1:ℕ):ℝ)) :
    Tendsto F atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  have hN : Tendsto (fun j => ((ι j+1:ℕ):ℝ)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).comp hι
  have hB' := (tendsto_inv_atTop_zero.comp hN).const_mul B
  exact squeeze_zero (fun _ => norm_nonneg _) hB (by simpa only [div_eq_mul_inv, mul_zero] using hB')

set_option maxHeartbeats 1500000 in
/-- The explicit fast scalar dielectric realizes the cell corrector condition
for an arbitrary bounded sequence of Bloch momenta and a diverging sequence
of positive integer microfrequencies. The material index (N) uses
microfrequency (N+1). -/
theorem moving_correctors_of_oscillatoryMaterial {c : ℝ} (hc : 0 < c)
    (lam : Physical.Diagonal n)
    (hs : ∀ j, ContDiff ℝ ∞ (lam j)) (hr : ∀ j x, 0 < lam j x ∧ lam j x < c)
    (hp : ∀ j, Physical.LatticePeriodic 1 (lam j))
    (k : ℕ → Symbol.Wavevector n) {κ : ℝ} (hκ : 0 ≤ κ) (hk : ∀ j i, |k j i| ≤ κ)
    {ι : ℕ → ℕ} (hι : Tendsto ι atTop atTop) :
    HasMovingCellCorrectors k
      (oscillatoryMaterial hc lam hs hr hp ∘ ι) (slowMaterial lam (fun j => (hs j).continuous) hp) := by
  classical
  have hcast : ∀ j, Physical.LatticePeriodic ((1:ℕ):ℝ) (lam j) := by
    simpa only [Nat.cast_one] using hp
  apply hasMovingCellCorrectors_of_axes
  intro q e
  let N (j : ℕ) := ι j + 1
  have hN (j : ℕ) : 0 < N j := Nat.succ_pos _
  let α (j : ℕ) : ℂ := ((N j:ℝ)⁻¹ : ℂ)
  let p := Physical.planeMomentum 1 q
  let W (l : Fin n) (x : Physical.X n) := Physical.phase p x * (fastAxis e l : ℂ)
  have hWp (l : Fin n) : Floquet.Periodic 1 (W l) := fun m x => by
    unfold W
    rw [phase_plane_periodic q m x]
  have hWc (l : Fin n) : Continuous (W l) :=
    (phase_plane_smooth q).continuous.mul continuous_const
  let w : Electric n := lp.single 2 q (modeAxis e)
  have hw : w = physicalCoefficients hWp hWc := (plane_mode_eq q e).symm
  let Q₀ (j : ℕ) (x : Physical.X n) := Physical.phase p x *
    (Physical.electricPotential c lam (N j) e x : ℂ)
  let S₀ (j : ℕ) (r l : Fin n) (x : Physical.X n) := Physical.phase p x *
    (Physical.skewPotential c lam (N j) e r l x : ℂ)
  let Q (j : ℕ) (x : Physical.X n) := α j * Q₀ j x
  let S (j : ℕ) (r l : Fin n) (x : Physical.X n) := -α j * S₀ j r l x
  have hQ₀s (j : ℕ) : ContDiff ℝ ∞ (Q₀ j) := (phase_plane_smooth q).mul
    (Complex.ofRealCLM.contDiff.comp (Physical.electricPotential_smooth hc lam hs hr (N j) e))
  have hS₀s (j : ℕ) (r l : Fin n) : ContDiff ℝ ∞ (S₀ j r l) :=
    (phase_plane_smooth q).mul
      (Complex.ofRealCLM.contDiff.comp (Physical.skewPotential_smooth hc lam hs hr (N j) e r l))
  have hQs (j : ℕ) : ContDiff ℝ 2 (Q j) :=
    (contDiff_const.mul (hQ₀s j)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hSs (j : ℕ) (r l : Fin n) : ContDiff ℝ 2 (S j r l) :=
    (contDiff_const.mul (hS₀s j r l)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hQp (j : ℕ) : Floquet.Periodic 1 (Q j) := fun m x => by
    unfold Q Q₀
    rw [phase_plane_periodic q m x]
    have hpq : Physical.LatticePeriodic 1 (Physical.electricPotential c lam (N j) e) := by
      simpa only [Nat.cast_one] using Physical.electricPotential_periodic c lam (P := 1) hcast (N j) e
    have hshift := real_periodic_complex hpq m x
    change (Physical.electricPotential c lam (N j) e (x + Floquet.latticeVector 1 m) : ℂ) =
      (Physical.electricPotential c lam (N j) e x : ℂ) at hshift
    rw [hshift]
  have hSp (j : ℕ) (r l : Fin n) : Floquet.Periodic 1 (S j r l) := fun m x => by
    unfold S S₀
    rw [phase_plane_periodic q m x]
    have hps : Physical.LatticePeriodic 1 (Physical.skewPotential c lam (N j) e r l) := by
      simpa only [Nat.cast_one] using Physical.skewPotential_periodic c lam (P := 1) hcast (N j) e r l
    have hshift := real_periodic_complex hps m x
    change (Physical.skewPotential c lam (N j) e r l (x + Floquet.latticeVector 1 m) : ℂ) =
      (Physical.skewPotential c lam (N j) e r l x : ℂ) at hshift
    rw [hshift]
  have hSa (j : ℕ) (r l : Fin n) (x : Physical.X n) : S j l r x = - S j r l x := by
    unfold S S₀
    rw [Physical.skewPotential_antisymm c lam (N j) e l r x, Complex.ofReal_neg]
    ring
  let F (j : ℕ) (l : Fin n) := Floquet.covD (k j) l (Q j)
  let V (j : ℕ) (l : Fin n) (x : Physical.X n) := -∑ r, Floquet.covD (k j) r (S j r l) x
  have hFp (j : ℕ) (l : Fin n) : Floquet.Periodic 1 (F j l) := (hQp j).covD (k j) l
  have hFc (j : ℕ) (l : Fin n) : Continuous (F j l) :=
    (Smooth.contDiff_covD (k j) l (hQs j)).continuous
  have hVp (j : ℕ) (l : Fin n) : Floquet.Periodic 1 (V j l) :=
    periodic_flux (k j) (hSp j) (hSs j) l
  have hVc (j : ℕ) (l : Fin n) : Continuous (V j l) := continuous_flux (k j) (hSs j) l
  let G (j : ℕ) : Electric n := physicalCoefficients (hFp j) (hFc j)
  let Ψ (j : ℕ) : Magnetic n := physicalCoefficients (F := fun a : Fin n × Fin n => S j a.1 a.2)
    (fun a => hSp j a.1 a.2) (fun a => (hSs j a.1 a.2).continuous)
  let C (j : ℕ) : Electric n := physicalCoefficients (hVp j) (hVc j)
  have hF (j : ℕ) (l : Fin n) (x : Physical.X n) :
      F j l x = α j * Physical.covD (k j) (Q₀ j) l x := by
    unfold F
    rw [← covD_eq]
    exact covD_const_mul (k j) (α j) l ((hQ₀s j).differentiable (by simp) x)
  have hV (j : ℕ) (l : Fin n) (x : Physical.X n) :
      V j l x = α j * ∑ r, Physical.covD (k j) (S₀ j r l) r x := by
    have hterm (r : Fin n) : Floquet.covD (k j) r (S j r l) x =
        (-α j) * Physical.covD (k j) (S₀ j r l) r x := by
      rw [← covD_eq]
      exact covD_const_mul (k j) (-α j) r ((hS₀s j r l).differentiable (by simp) x)
    unfold V
    simp_rw [hterm, ← Finset.mul_sum, neg_mul, neg_neg]
  obtain ⟨K, hK, hB⟩ := Physical.corrector_uniform hc lam hs hr (P := 1) (by decide) hcast
  let κ' := κ + ∑ i, |p i|
  have hκ' : 0 ≤ κ' := add_nonneg hκ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hkp (j : ℕ) (i : Fin n) : |(k j+p) i| ≤ κ' :=
    (abs_add_le _ _).trans (add_le_add (hk j i)
      (Finset.single_le_sum (f := fun r => |p r|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  have hα (j : ℕ) : ‖α j‖ = (N j:ℝ)⁻¹ := by
    unfold α
    rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hα₁ (j : ℕ) : ‖α j‖ ≤ 1 := by
    rw [hα]
    apply inv_le_one_of_one_le₀
    exact_mod_cast hN j
  refine ⟨G, Ψ, C, (fun j => exterior_gradient (k j) (hQp j) (hQs j)), ?_,
    (fun j => ⟨alternating_of_physical (hSp j) (fun r l => (hSs j r l).continuous) (hSa j),
      codifferential_of_physical (k j) (hSp j) (hSs j)⟩), ?_, ?_⟩
  · refine ⟨Real.sqrt (Fintype.card (Fin n)) * (K+κ'*K), fun j => ?_⟩
    apply physicalCoefficients_norm_le _ _ (add_nonneg hK (mul_nonneg hκ' hK))
    intro l x
    obtain ⟨hq, _, hg, _, _⟩ := hB e l l (N j) (hN j) x
    rw [hF, Physical.covD_phase_real (k j) p
      ((Physical.electricPotential_smooth hc lam hs hr (N j) e).differentiable (by simp) x),
      show α j * (Physical.phase p x *
        Physical.covPart (k j+p) (Physical.electricPotential c lam (N j) e) l x) =
        Physical.phase p x * (α j * Physical.covPart (k j+p)
          (Physical.electricPotential c lam (N j) e) l x) by ring,
      norm_mul, Physical.norm_phase, one_mul]
    unfold Physical.covPart
    rw [mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · change ‖((N j:ℝ)⁻¹ : ℂ) * (_ : ℂ)‖ ≤ K
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hg
    · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact ((mul_le_mul_of_nonneg_right (hα₁ j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
        (one_mul _)).trans (mul_le_mul (hkp j l) hq (abs_nonneg _) hκ')
  · apply norm_decay_of_div hι (B := Real.sqrt (Fintype.card (Fin n × Fin n)) * K)
    intro j
    rw [mul_div_assoc]
    apply physicalCoefficients_norm_le _ _ (div_nonneg hK (Nat.cast_nonneg _))
    rintro ⟨r,l⟩ x
    have hb := (hB e r l (N j) (hN j) x).2.1
    change ‖-α j * (Physical.phase p x * (Physical.skewPotential c lam (N j) e r l x : ℂ))‖ ≤ _
    rw [norm_mul, norm_neg, norm_mul, Physical.norm_phase, one_mul, Complex.norm_real,
      Real.norm_eq_abs, hα, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (Nat.cast_nonneg _))
  · -- Package the pointwise defect as a continuous periodic coefficient field.
    obtain ⟨B, hB₀, hBplane⟩ := Physical.plane_corrector_uniform hc lam hs hr (P := 1)
      (by decide) hcast p hκ
    let a (j : ℕ) := Physical.scalar c lam (N j)
    let R (j : ℕ) (l : Fin n) (x : Physical.X n) :=
      (a j x : ℂ) * (W l x + F j l x) - (lam l x : ℂ) * W l x - V j l x
    have haz (j : ℕ) : Physical.LatticePeriodic 1 (a j) := by
      simpa only [Nat.cast_one] using Physical.scalar_periodic c lam (P := 1) hcast (N j)
    have hac (j : ℕ) : Continuous (a j) := (Physical.scalar_smooth hc lam hs hr (N j)).continuous
    have hRp (j : ℕ) (l : Fin n) : Floquet.Periodic 1 (R j l) := fun m x => by
      unfold R
      have haj := real_periodic_complex (haz j) m x
      have hlj := real_periodic_complex (hp l) m x
      change (a j (x + Floquet.latticeVector 1 m) : ℂ) = (a j x : ℂ) at haj
      change (lam l (x + Floquet.latticeVector 1 m) : ℂ) = (lam l x : ℂ) at hlj
      rw [haj, hWp l m x, hFp j l m x, hlj, hVp j l m x]
    have hRc (j : ℕ) (l : Fin n) : Continuous (R j l) :=
      (((Complex.continuous_ofReal.comp (hac j)).mul ((hWc l).add (hFc j l))).sub
        ((Complex.continuous_ofReal.comp (hs l).continuous).mul (hWc l))).sub (hVc j l)
    have hR (j : ℕ) (l : Fin n) (x : Physical.X n) : ‖R j l x‖ ≤ B/(N j:ℝ) := by
      have hh := hBplane (k j) (hk j) e l (N j) (hN j) x
      unfold R a W
      rw [hF, hV, sub_sub]
      have hae : (lam l x : ℂ) * (Physical.phase p x * (fastAxis e l : ℂ)) =
          Physical.phase p x * (lam e x : ℂ) * (fastAxis e l : ℂ) := by
        by_cases he : l = e
        · subst l; ring
        · simp [fastAxis, he]
      rwa [hae]
    have hRrepr (j : ℕ) :
        (oscillatoryMaterial hc lam hs hr hp (ι j)) (w+G j) -
          slowMaterial lam (fun l => (hs l).continuous) hp w - C j =
        physicalCoefficients (hRp j) (hRc j) := by
      let H := cellFourier n (Fin n)
      apply H.injective
      simp only [map_sub]
      apply Lp.ext
      have hmul : ∀ᵐ z ∂volume, H (oscillatoryMaterial hc lam hs hr hp (ι j) (w+G j)) z =
          (realOnCell (haz j) (hac j) z : ℂ) • H (w+G j) z :=
        scalarMaterial_ae (realOnCell (haz j) (hac j))
          (realOnCell (haz j) (hac j)).continuous.aemeasurable
          (realOnCell_aeBound (haz j) (hac j)) (w+G j)
      have hdiag : ∀ᵐ z ∂volume, ∀ l,
          H (slowMaterial lam (fun l => (hs l).continuous) hp w) z l =
            (realOnCell (hp l) (hs l).continuous z : ℂ) * H w z l :=
        diagonalMaterial_ae (fun l => realOnCell (hp l) (hs l).continuous)
        (fun l => (realOnCell (hp l) (hs l).continuous).continuous.aemeasurable)
        (M := ∑ l, ‖realOnCell (hp l) (hs l).continuous‖)
        (fun l => (realOnCell_aeBound (hp l) (hs l).continuous).mono fun z h => h.trans
          (Finset.single_le_sum (f := fun i => ‖realOnCell (hp i) (hs i).continuous‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ l))) w
      change ∀ᵐ z ∂volume, (H (oscillatoryMaterial hc lam hs hr hp (ι j) (w+G j)) -
        H (slowMaterial lam (fun l => (hs l).continuous) hp w) - H (C j)) z =
        H (physicalCoefficients (hRp j) (hRc j)) z
      have hsum := Lp.coeFn_add (H w) (H (G j))
      have hWval : H w =ᵐ[volume] torusVector (profilesOnCell hWp hWc) := by
        rw [hw]
        exact continuousCoefficients_ae (profilesOnCell hWp hWc)
      filter_upwards [hmul, hdiag, hsum, hWval,
        continuousCoefficients_ae (profilesOnCell (hFp j) (hFc j)),
        continuousCoefficients_ae (profilesOnCell (hVp j) (hVc j)),
        continuousCoefficients_ae (profilesOnCell (hRp j) (hRc j)),
        Lp.coeFn_sub (H (oscillatoryMaterial hc lam hs hr hp (ι j) (w+G j)) -
          H (slowMaterial lam (fun l => (hs l).continuous) hp w)) (H (C j)),
        Lp.coeFn_sub (H (oscillatoryMaterial hc lam hs hr hp (ι j) (w+G j)))
          (H (slowMaterial lam (fun l => (hs l).continuous) hp w))]
        with z hmul' hdiag' hsum' hw' hg' hc' hr' hsub₁ hsub₂
      apply PiLp.ext
      intro l
      obtain ⟨x, rfl⟩ := Smooth.cellProjection_surjective (d := n) (show (1:ℝ) ≠ 0 by norm_num) z
      rw [hsub₁, Pi.sub_apply, hsub₂, Pi.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
        hmul', hdiag' l, PiLp.smul_apply, smul_eq_mul]
      rw [map_add, hsum', Pi.add_apply, PiLp.add_apply]
      change H (G j) (Smooth.cellProjection 1 x) = _ at hg'
      change H (C j) (Smooth.cellProjection 1 x) = _ at hc'
      change H (physicalCoefficients (hRp j) (hRc j)) (Smooth.cellProjection 1 x) = _ at hr'
      rw [hw', hg', hc', hr', realOnCell_projection, realOnCell_projection]
      simp only [torusVector, profilesOnCell, ContinuousMap.coe_mk, PiLp.toLp_apply,
        Smooth.descendCell_projection, R]
    apply norm_decay_of_div hι (B := Real.sqrt (Fintype.card (Fin n)) * B)
    intro j
    change ‖oscillatoryMaterial hc lam hs hr hp (ι j) (w+G j) -
      slowMaterial lam (fun l => (hs l).continuous) hp w - C j‖ ≤ _
    rw [hRrepr j, mul_div_assoc]
    exact physicalCoefficients_norm_le _ _ (div_nonneg hB₀ (Nat.cast_nonneg _)) (hR j)

end MaxwellND.Cell

#print axioms MaxwellND.Cell.moving_correctors_of_oscillatoryMaterial
