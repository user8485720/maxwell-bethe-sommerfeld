import Maxwell.CollarSmoothing
import Maxwell.PhysicalSmoothing

/-! # Resolvent retention for the collared smoothing sequence -/

noncomputable section
namespace Maxwell.CollarSmoothing

open Set Filter MeasureTheory
open scoped BoundedContinuousFunction ContDiff Topology

local instance collarRetentionMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private theorem reciprocal_lower_piecewiseComposite {w m M : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2)
    (b s : Space →ᵇ ℝ) (hb : InvariantUnder latticeTranslate b)
    (hs : InvariantUnder latticeTranslate s) (hm : 0 < m)
    (hbl : ∀ x, b x ∈ Icc m M) (hsl : ∀ x, s x ∈ Icc m M) :
    ∀ᵐ q ∂volume, M⁻¹ ≤ (piecewiseCompositeOnTorus w b s hb hs q)⁻¹ :=
  .of_forall fun q => by
    have h := piecewiseCompositeOnTorus_mem_Icc hw hw' b s hb hs hbl hsl q
    exact inv_anti₀ (hm.trans_le h.1) h.2

/-- The exact cell material of the sharp composite. The reciprocal is used
only to invoke the measurable multiplication construction. -/
def piecewiseCompositeCellMaterial {w m M : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2)
    (b s : Space →ᵇ ℝ) (hb : InvariantUnder latticeTranslate b)
    (hs : InvariantUnder latticeTranslate s) (hm : 0 < m) (hM : 0 < M)
    (hbl : ∀ x, b x ∈ Icc m M) (hsl : ∀ x, s x ∈ Icc m M) : Fiber.CellL2 →L[ℂ] Fiber.CellL2 :=
  Fiber.conjugateReciprocal Fiber.cellFourier (fun q => (piecewiseCompositeOnTorus w b s hb hs q)⁻¹)
    (piecewiseCompositeOnTorus_measurable w b s hb hs).aemeasurable.inv
    (inv_pos.mpr hM) (reciprocal_lower_piecewiseComposite hw hw' b s hb hs hm hbl hsl)

/-- The cell multiplier acts by the permittivity itself almost everywhere. -/
theorem piecewiseCompositeCellMaterial_ae {w m M : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2)
    (b s : Space →ᵇ ℝ) (hb : InvariantUnder latticeTranslate b)
    (hs : InvariantUnder latticeTranslate s) (hm : 0 < m) (hM : 0 < M)
    (hbl : ∀ x, b x ∈ Icc m M) (hsl : ∀ x, s x ∈ Icc m M) (u : Fiber.CellL2) :
    ∀ᵐ q ∂volume, Fiber.cellFourier (piecewiseCompositeCellMaterial hw hw' b s hb hs hm hM hbl hsl u) q =
      (piecewiseCompositeOnTorus w b s hb hs q : ℂ) • Fiber.cellFourier u q := by
  let r := fun q => (piecewiseCompositeOnTorus w b s hb hs q)⁻¹
  let hr : AEMeasurable r volume := (piecewiseCompositeOnTorus_measurable w b s hb hs).aemeasurable.inv
  let hl : ∀ᵐ q ∂volume, M⁻¹ ≤ r q :=
    reciprocal_lower_piecewiseComposite hw hw' b s hb hs hm hbl hsl
  let v := l2ReciprocalMultiplier r hr (inv_pos.mpr hM) hl (Fiber.cellFourier u)
  have hv : Fiber.cellFourier (piecewiseCompositeCellMaterial hw hw' b s hb hs hm hM hbl hsl u) = v :=
    Fiber.cellFourier.apply_symm_apply v
  rw [hv]
  filter_upwards [l2ReciprocalMultiplier_ae r hr (inv_pos.mpr hM) hl (Fiber.cellFourier u)] with q hq
  simpa only [r, ← Complex.ofReal_inv, inv_inv] using hq

/-- At a fixed integer insertion scale, all sufficiently late explicit
smooth, collared approximants retain the compact positive resolvent set of
the sharp composite's cell kernels. The same iterates have the prescribed
ellipticity and contrast bounds. -/
theorem eventually_smoothComposite_integerRescale_retains {w δ m M : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1 / 2) (b s : Space →ᵇ ℝ) (N : ℕ)
    (hb : SmoothCollarDielectric b) (hs : InvariantUnder latticeTranslate s)
    (hss : ContDiff ℝ ∞ (s : Space → ℝ))
    (hflat : ∀ x ∈ stripe w, b x = 1) (hδ : 0 ≤ δ) (hcontrast : ∀ x, |s x - 1| ≤ δ)
    (hm : 0 < m) (hM : 0 < M) (hbl : ∀ x, b x ∈ Icc m M) (hsl : ∀ x, s x ∈ Icc m M)
    {Z : Set ℝ} (hZ : IsCompact Z) (hz : ∀ z ∈ Z, 0 < z)
    (hexcl : ∀ k ∈ Bloch.momentumBox 1, ∀ z ∈ Z,
      Fiber.NoCellMode (2 * Real.pi) k
        (piecewiseCompositeCellMaterial hw hw' b (integerRescale N s) hb.1
          (periodic_integerRescale N hs) hm hM hbl (fun x => hsl ((N : ℝ) • x))) (z : ℂ)) :
    ∀ᶠ n : ℕ in atTop,
      SmoothCollarDielectric (smoothComposite w b (integerRescale N s) n) ∧
      dist (smoothComposite w b (integerRescale N s) n) b ≤ δ ∧
      (∀ x, smoothComposite w b (integerRescale N s) n x ∈ Icc m M) ∧
      ∀ z ∈ Z, RealResolvent (smoothComposite w b (integerRescale N s) n) z := by
  let sN := integerRescale N s
  let hpN := periodic_integerRescale N hs
  let ε (n : ℕ) := smoothComposite w b sN n
  let hpε (n : ℕ) := blochPeriodic_of_invariant (smoothComposite_periodic w b sN n hb.1 hpN)
  let p := piecewiseCompositeOnTorus w b sN hb.1 hpN
  have hslN (x : Space) : sN x ∈ Icc m M := hsl ((N : ℝ) • x)
  have hBounds (n : ℕ) (x : Space) : ε n x ∈ Icc m M :=
    smoothComposite_mem_Icc w b sN n hbl hslN x
  have hSharp (q : Bloch.BrillouinTorus) : p q ∈ Icc m M :=
    piecewiseCompositeOnTorus_mem_Icc hw hw' b sN hb.1 hpN hbl hslN q
  have hConv := tendsto_smoothComposite_cell_l1 hw hw' b sN hb.1 hpN
  have hRes := eventually_realResolvent_of_cell_l1 (T := 1) zero_lt_one ε hpε hm hM
    (fun n x => (hBounds n x).1) (fun n x => (hBounds n x).2) p
    (piecewiseCompositeOnTorus_measurable w b sN hb.1 hpN).aemeasurable
    (Eventually.of_forall fun q => (hSharp q).1) (Eventually.of_forall fun q => (hSharp q).2)
    hConv hZ hz (by
      intro k hk z hz'
      simpa only [div_one] using hexcl k hk z hz')
  filter_upwards [hRes] with n hn
  obtain ⟨hcol, hdist⟩ := smoothComposite_integerRescale_collared hw hw' b s N n hb hs hss
    (fun x => hm.trans_le (hsl x).1) hflat hδ hcontrast
  exact ⟨hcol, hdist, hBounds n, hn⟩

/-- The sharp interface changes the full cell material operator by no more
than the seed contrast when the background is vacuum throughout the strips. -/
theorem norm_piecewiseCompositeCellMaterial_sub_le {w m M δ : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1 / 2) (b s : Space →ᵇ ℝ)
    (hb : InvariantUnder latticeTranslate b) (hs : InvariantUnder latticeTranslate s)
    (hm : 0 < m) (hM : 0 < M) (hbl : ∀ x, b x ∈ Icc m M) (hsl : ∀ x, s x ∈ Icc m M)
    (hflat : ∀ x ∈ stripe w, b x = 1) (hδ : 0 ≤ δ) (hcontrast : ∀ x, |s x - 1| ≤ δ) :
    ‖piecewiseCompositeCellMaterial hw hw' b s hb hs hm hM hbl hsl -
      Fiber.cellMaterial one_ne_zero b (blochPeriodic_of_invariant hb)‖ ≤ δ := by
  classical
  let A := piecewiseCompositeCellMaterial hw hw' b s hb hs hm hM hbl hsl
  let B := Fiber.cellMaterial one_ne_zero b (blochPeriodic_of_invariant hb)
  apply ContinuousLinearMap.opNorm_le_bound _ hδ
  intro u
  rw [← Fiber.cellFourier.norm_map ((A - B) u), ← Fiber.cellFourier.norm_map u]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hlin : Fiber.cellFourier ((A - B) u) = Fiber.cellFourier (A u) - Fiber.cellFourier (B u) := by
    rw [ContinuousLinearMap.sub_apply, map_sub]
  rw [hlin]
  filter_upwards [Lp.coeFn_sub (Fiber.cellFourier (A u)) (Fiber.cellFourier (B u)),
    piecewiseCompositeCellMaterial_ae hw hw' b s hb hs hm hM hbl hsl u,
    Fiber.cellMaterial_ae one_ne_zero b (blochPeriodic_of_invariant hb) u] with q hsub hA hB
  have heqA : Fiber.cellFourier (A u) q =
      (piecewiseCompositeOnTorus w b s hb hs q : ℂ) • Fiber.cellFourier u q := hA
  have heqB : Fiber.cellFourier (B u) q =
      Fiber.materialOnTorus one_ne_zero b (blochPeriodic_of_invariant hb) q • Fiber.cellFourier u q := hB
  rw [hsub, Pi.sub_apply, heqA, heqB, ← sub_smul, norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  obtain ⟨x, rfl⟩ := Fiber.cellProjection_surjective (T := 1) one_ne_zero q
  rw [Fiber.materialOnTorus_projection, piecewiseCompositeOnTorus_projection hw hw' b s hb hs,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  by_cases hx : x ∈ stripe w
  · simpa [piecewiseComposite, hx, hflat x hx] using hcontrast x
  · simpa [piecewiseComposite, hx] using hδ

/-- A uniform background pair estimate with an absorbable perturbation
certifies exact kernel exclusion for the actual sharp interface. -/
theorem noCellMode_piecewiseComposite_of_pairBound {w m M δ C : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1 / 2) (b s : Space →ᵇ ℝ)
    (hb : InvariantUnder latticeTranslate b) (hs : InvariantUnder latticeTranslate s)
    (hm : 0 < m) (hM : 0 < M) (hbl : ∀ x, b x ∈ Icc m M) (hsl : ∀ x, s x ∈ Icc m M)
    (hflat : ∀ x ∈ stripe w, b x = 1) (hδ : 0 ≤ δ) (hcontrast : ∀ x, |s x - 1| ≤ δ)
    (hC : 0 ≤ C) (hsmall : C * δ < 1) (k : Fiber.Wave) (z : ℂ)
    (hpair : Fiber.CellPairBound (2 * Real.pi) k
      (Fiber.cellMaterial one_ne_zero b (blochPeriodic_of_invariant hb)) z C) :
    Fiber.NoCellMode (2 * Real.pi) k (piecewiseCompositeCellMaterial hw hw' b s hb hs hm hM hbl hsl) z := by
  let A := piecewiseCompositeCellMaterial hw hw' b s hb hs hm hM hbl hsl
  let B := Fiber.cellMaterial one_ne_zero b (blochPeriodic_of_invariant hb)
  intro H E hH hE
  have he := hpair H E (A E) (z • H) hH hE
  simp only [sub_self, norm_zero, add_zero] at he
  have hnorm : ‖A E - B E‖ ≤ δ * ‖E‖ :=
    ((A - B).le_opNorm E).trans (mul_le_mul_of_nonneg_right
      (norm_piecewiseCompositeCellMaterial_sub_le hw hw' b s hb hs hm hM hbl hsl hflat hδ hcontrast)
      (norm_nonneg _))
  have hbnd : ‖H‖ + ‖E‖ ≤ (C * δ) * ‖E‖ := by
    simpa only [mul_assoc] using he.trans (mul_le_mul_of_nonneg_left hnorm hC)
  have hE₀ : ‖E‖ = 0 := by
    by_contra hn
    have hp := (norm_nonneg E).lt_of_ne' hn
    have hv := mul_lt_of_lt_one_left hp hsmall
    linarith [norm_nonneg H]
  exact ⟨norm_eq_zero.mp (by simpa only [hE₀, add_zero, mul_zero, le_antisymm_iff, norm_nonneg, and_true] using hbnd),
    norm_eq_zero.mp hE₀⟩

theorem exists_vacuum_stripe (b : Space →ᵇ ℝ) (hb : SmoothCollarDielectric b) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧ ∀ x ∈ stripe w, b x = 1 := by
  obtain ⟨r, hr, hflat⟩ := hb.2.2.2
  refine ⟨min r (1 / 2), lt_min hr (by norm_num), min_le_right _ _, ?_⟩
  rintro x ⟨i, k, hk⟩
  exact hflat x i k (hk.trans_le (min_le_left _ _))

/-- A positive periodic background has one sup-norm tolerance that retains
all its excluded energies in a prescribed compact set. -/
theorem old_resolvent_radius (b : Space →ᵇ ℝ) (hb : SmoothCollarDielectric b)
    {K : Set ℝ} (hK : IsCompact K) (hOld : ∀ z ∈ K, RealResolvent b z) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ b' : Space →ᵇ ℝ, SmoothCollarDielectric b' →
      dist b' b < τ → ∀ z ∈ K, RealResolvent b' z := by
  let a : PositivePeriodicCoefficient latticeTranslate := ⟨b, hb.1, hb.2.1⟩
  obtain ⟨τ, hτ, hstable⟩ := gap_radius_of_closed_spectrum_graph
    (fun g : PositivePeriodicCoefficient latticeTranslate => RealSpectrum g.val)
    (isClosed_spectrum_graph_of_uniform_ellipticity latticeTranslate (fun g =>
      periodic_uniform_lower_bound g.val g.property.1 g.property.2))
    a K hK (fun z hz => not_not_intro (hOld z hz))
  refine ⟨τ, hτ, fun b' hb' hd z hz => ?_⟩
  have h := hstable ⟨b', hb'.1, hb'.2.1⟩ (by change dist b b' < τ; rwa [dist_comm]) hz
  exact not_not.mp h

/-- A compact old resolvent set is retained for every iterate within the
background tolerance. For all late iterates the excluded compact energies
certified by the sharp composite are retained at the same time. -/
theorem eventually_collared_integerRescale_preserves_old_and_new {w δ m M τ : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1 / 2) (b s : Space →ᵇ ℝ) (N : ℕ)
    (hb : SmoothCollarDielectric b) (hs : InvariantUnder latticeTranslate s)
    (hss : ContDiff ℝ ∞ (s : Space → ℝ))
    (hflat : ∀ x ∈ stripe w, b x = 1) (hδ : 0 ≤ δ) (hcontrast : ∀ x, |s x - 1| ≤ δ)
    (hm : 0 < m) (hM : 0 < M) (hbl : ∀ x, b x ∈ Icc m M) (hsl : ∀ x, s x ∈ Icc m M)
    {K Z : Set ℝ}
    (hOld : ∀ b' : Space →ᵇ ℝ, SmoothCollarDielectric b' → dist b' b < τ →
      ∀ z ∈ K, RealResolvent b' z) (hsmall : δ < τ)
    (hZ : IsCompact Z) (hz : ∀ z ∈ Z, 0 < z)
    (hexcl : ∀ k ∈ Bloch.momentumBox 1, ∀ z ∈ Z,
      Fiber.NoCellMode (2 * Real.pi) k
        (piecewiseCompositeCellMaterial hw hw' b (integerRescale N s) hb.1
          (periodic_integerRescale N hs) hm hM hbl (fun x => hsl ((N : ℝ) • x))) (z : ℂ)) :
    ∀ᶠ n : ℕ in atTop,
      SmoothCollarDielectric (smoothComposite w b (integerRescale N s) n) ∧
      dist (smoothComposite w b (integerRescale N s) n) b ≤ δ ∧
      (∀ x, smoothComposite w b (integerRescale N s) n x ∈ Icc m M) ∧
      ∀ z ∈ K ∪ Z, RealResolvent (smoothComposite w b (integerRescale N s) n) z := by
  filter_upwards [eventually_smoothComposite_integerRescale_retains hw hw' b s N hb hs hss hflat hδ
    hcontrast hm hM hbl hsl hZ hz hexcl] with n hn
  obtain ⟨hcollar, hdist, hmaterial, hres⟩ := hn
  exact ⟨hcollar, hdist, hmaterial, fun z hzmem =>
    hzmem.elim (hOld _ hcollar (hdist.trans_lt hsmall) z) (hres z)⟩

/-- A weak scalar seed has the exactly scaled standalone resolvent window.
If the sharp interface excludes that window in its cell kernels, the explicit
smooth collared sequence eventually keeps both the scaled window and the
compact old resolvent set. -/
theorem eventually_collared_scaled_seed_retains {w δ m M τ : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1 / 2) (b s : Space →ᵇ ℝ) {N : ℕ} (hN : 0 < N)
    (hb : SmoothCollarDielectric b) (hs : IsDielectric s δ)
    (hss : ContDiff ℝ ∞ (s : Space → ℝ)) (hflat : ∀ x ∈ stripe w, b x = 1)
    (hm : 0 < m) (hM : 0 < M) (hbl : ∀ x, b x ∈ Icc m M) (hsl : ∀ x, s x ∈ Icc m M)
    {K Z : Set ℝ}
    (hOld : ∀ b' : Space →ᵇ ℝ, SmoothCollarDielectric b' → dist b' b < τ →
      ∀ z ∈ K, RealResolvent b' z) (hsmall : δ < τ)
    (hZ : IsCompact Z) (hz : ∀ z ∈ Z, 0 < z) (hseed : ∀ z ∈ Z, RealResolvent s z)
    (hexcl : ∀ k ∈ Bloch.momentumBox 1, ∀ z ∈ Z,
      Fiber.NoCellMode (2 * Real.pi) k
        (piecewiseCompositeCellMaterial hw hw' b (integerRescale N s) hb.1
          (periodic_integerRescale N hs.1) hm hM hbl (fun x => hsl ((N : ℝ) • x)))
        (((N : ℝ)^2 * z : ℝ) : ℂ)) :
    (∀ z ∈ Z, RealResolvent (integerRescale N s) ((N : ℝ)^2 * z)) ∧
    (∀ᶠ n : ℕ in atTop,
      SmoothCollarDielectric (smoothComposite w b (integerRescale N s) n) ∧
      dist (smoothComposite w b (integerRescale N s) n) b ≤ δ ∧
      (∀ x, smoothComposite w b (integerRescale N s) n x ∈ Icc m M) ∧
      (∀ z ∈ K, RealResolvent (smoothComposite w b (integerRescale N s) n) z) ∧
      ∀ z ∈ Z, RealResolvent (smoothComposite w b (integerRescale N s) n) ((N : ℝ)^2 * z)) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  let e (z : ℝ) := (N : ℝ)^2 * z
  have hesc (z : ℝ) (hz' : z ∈ Z) : RealResolvent (integerRescale N s) (e z) :=
    (realResolvent_dilation_iff s (Units.mk0 (N : ℝ) hN'.ne') z).mpr (hseed z hz')
  refine ⟨hesc, ?_⟩
  have hδ : 0 ≤ δ := dist_nonneg.trans hs.2.2.le
  have hd (x : Space) : |s x - 1| ≤ δ := by
    have h := BoundedContinuousFunction.dist_coe_le_dist
      (f := s) (g := BoundedContinuousFunction.const Space 1) x
    exact (show |s x - 1| ≤ _ by simpa only [Real.dist_eq, BoundedContinuousFunction.const_apply] using h).trans hs.2.2.le
  have hZ' : IsCompact (e '' Z) := hZ.image (continuous_const.mul continuous_id)
  have hz' (z : ℝ) (hz₁ : z ∈ e '' Z) : 0 < z := by
    obtain ⟨y, hy, rfl⟩ := hz₁
    exact mul_pos (sq_pos_of_pos hN') (hz y hy)
  have hexcl' (k : Fiber.Wave) (hk : k ∈ Bloch.momentumBox 1) (z : ℝ) (hz₁ : z ∈ e '' Z) :
      Fiber.NoCellMode (2 * Real.pi) k
        (piecewiseCompositeCellMaterial hw hw' b (integerRescale N s) hb.1
          (periodic_integerRescale N hs.1) hm hM hbl (fun x => hsl ((N : ℝ) • x))) (z : ℂ) := by
    obtain ⟨y, hy, rfl⟩ := hz₁
    exact hexcl k hk y hy
  filter_upwards [eventually_collared_integerRescale_preserves_old_and_new hw hw' b s N hb hs.1 hss
    hflat hδ hd hm hM hbl hsl hOld hsmall hZ' hz' hexcl'] with n hn
  obtain ⟨hcol, hdist, hbounds, hres⟩ := hn
  exact ⟨hcol, hdist, hbounds, fun z hz₁ => hres z (Or.inl hz₁),
    fun z hz₁ => hres (e z) (Or.inr (mem_image_of_mem e hz₁))⟩

end Maxwell.CollarSmoothing
