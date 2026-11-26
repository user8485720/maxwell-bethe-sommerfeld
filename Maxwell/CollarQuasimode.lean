import Maxwell.CollarLocalization
import Maxwell.CellInteriorCutoff

/-! # Periodic quasi-modes produced by sharp composite localization -/

noncomputable section
namespace Maxwell.CollarSmoothing

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Topology

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

set_option maxHeartbeats 800000

/-- The interior localization transfers an exact sharp composite mode to a
periodic quasi-mode, with the first-order estimates unchanged by phase reset. -/
theorem sharpComposite_periodic_quasimode {w m M C : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2)
    (b s : Space →ᵇ ℝ) (hb : InvariantUnder latticeTranslate b)
    (hs : InvariantUnder latticeTranslate s) (hm : 0 < m) (hM : 0 < M)
    (hbl : ∀ x, b x ∈ Icc m M) (hsl : ∀ x, s x ∈ Icc m M)
    {N : ℕ} (hN : 0 < N) (hC : 0 ≤ C) {k : Fiber.Wave} {z : ℂ}
    (hseed : ∀ H E c d : Fiber.CellL2,
      Fiber.CellCurl (2 * Real.pi) k H c → Fiber.CellCurl (2 * Real.pi) k E d →
      ‖H‖ + ‖E‖ ≤ C / (N : ℝ) *
        (‖c - (N : ℂ) • Fiber.cellMaterial one_ne_zero s (blochPeriodic_of_invariant hs) E‖ +
          ‖d - ((N : ℂ) * z) • H‖))
    {H E : Fiber.CellL2}
    (hH : Fiber.CellCurl (2 * Real.pi) k H ((N : ℂ) •
      piecewiseCompositeCellMaterial hw hw' b s hb hs hm hM hbl hsl E))
    (hE : Fiber.CellCurl (2 * Real.pi) k E (((N : ℂ) * z) • H)) :
    let A := piecewiseCompositeCellMaterial hw hw' b s hb hs hm hM hbl hsl
    let q := C / (N : ℝ) * (collarDerivativeBound / w)
    ∃ H' E' f g : Fiber.CellL2,
      Fiber.CellCurl (2 * Real.pi) 0 H' ((N : ℂ) • A E' + f) ∧
      Fiber.CellCurl (2 * Real.pi) 0 E' (((N : ℂ) * z) • H' + g) ∧
      ‖H‖ - q ^ 16 * (‖H‖ + ‖E‖) ≤ ‖H'‖ ∧
      ‖f‖ + ‖g‖ ≤ collarDerivativeBound / w * q ^ 16 * (‖H‖ + ‖E‖) := by
  dsimp only
  let A := piecewiseCompositeCellMaterial hw hw' b s hb hs hm hM hbl hsl
  let q := C / (N : ℝ) * (collarDerivativeBound / w)
  obtain ⟨_, _, hloss, herror⟩ := sharpComposite_interior_localization
    hw hw' b s hb hs hm hM hbl hsl hN hC hseed hH hE
  have hT : (0 : ℝ) < 1 := zero_lt_one
  let r := w / (8 * Real.pi)
  have hr : 0 < r := div_pos hw (by positivity)
  let χ := cellInteriorCutoff w
  let hp := cellInteriorCutoff_periodic w
  let hc := cellInteriorCutoff_smooth w
  have hface (x : Space) (i : Fin 3) (n : ℤ) (h : |x i - 1 * (n : ℝ)| < r) : χ x = 0 := by
    apply cellInteriorCutoff_zero_on_inner hw
    exact ⟨i, n, by simpa only [one_mul] using h⟩
  let dχ := cellInteriorCutoffDerivative hw
  let hdp := cellInteriorCutoffDerivative_periodic hw
  let hd := cellInteriorCutoffDerivative_eq hw
  let L := Fiber.interiorPhaseMul hT hr χ hc hface k
  let R := Fiber.interiorPhaseError hT hr χ hc hface k
  have hlA (u : Fiber.CellL2) : L (A u) = A (L u) := by
    let a := fun t : Bloch.BrillouinTorus => (piecewiseCompositeOnTorus w b s hb hs t : ℂ)
    let ha := piecewiseCompositeCellMaterial_ae hw hw' b s hb hs hm hM hbl hsl
    exact Fiber.interiorPhaseMul_intertwines hT hr χ hp hc hface k A A a a ha ha
      (Eventually.of_forall fun t => by rw [sub_self, zero_mul]) u
  have hH₁ : Fiber.CellCurl (2 * Real.pi / 1) k H ((N : ℂ) • A E) := by
    simpa only [div_one] using hH
  have hE₁ : Fiber.CellCurl (2 * Real.pi / 1) k E (((N : ℂ) * z) • H) := by
    simpa only [div_one] using hE
  have h₁ := hH₁.interior_phase_cutoff hT hr χ hp hc hface dχ hdp hd
  have h₂ := hE₁.interior_phase_cutoff hT hr χ hp hc hface dχ hdp hd
  have hgh : Fiber.CellCurl (2 * Real.pi) 0 (L H) (L ((N : ℂ) • A E) + R H) := by
    simpa only [div_one] using h₁.1
  have hge : Fiber.CellCurl (2 * Real.pi) 0 (L E) (L (((N : ℂ) * z) • H) + R E) := by
    simpa only [div_one] using h₂.1
  rw [map_smul, hlA] at hgh
  rw [map_smul] at hge
  have hnH : ‖L H‖ = ‖interiorCutoffOperator w H‖ := h₁.2.1
  have hrH : ‖R H‖ = ‖interiorCutoffError hw H‖ := by
    simpa only [map_zero, zero_add] using h₁.2.2 0 H
  have hrE : ‖R E‖ = ‖interiorCutoffError hw E‖ := by
    simpa only [map_zero, zero_add] using h₂.2.2 0 E
  refine ⟨L H, L E, R H, R E, hgh, hge, ?_, ?_⟩
  · rw [hnH]
    have htri := norm_sub_norm_le H (interiorCutoffOperator w H)
    linarith [norm_nonneg (E - interiorCutoffOperator w E)]
  · rwa [hrH, hrE]

/-- For the physical width 1/√N, the periodic magnetic component keeps at
least half its normalized mass. Restoring the physical electric field costs
one factor N in the defect bound, which still decays as N^(-13/2). -/
theorem eventually_sharpComposite_periodic_physical_quasimode {C Emax m M : ℝ}
    (hC : 0 ≤ C) (hEmax : 0 ≤ Emax) (hm : 0 < m) (hM : 0 < M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
      let w := (Real.sqrt (N : ℝ))⁻¹
      ∀ hw' : w ≤ 1 / 2,
      ∀ (b s : Space →ᵇ ℝ) (hb : InvariantUnder latticeTranslate b)
        (hs : InvariantUnder latticeTranslate s)
        (hbl : ∀ x, b x ∈ Icc m M) (hsl : ∀ x, s x ∈ Icc m M)
        (k : Fiber.Wave) (z : ℂ),
      let A := piecewiseCompositeCellMaterial (inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN)))
        hw' b s hb hs hm hM hbl hsl
      (∀ H E c d : Fiber.CellL2,
        Fiber.CellCurl (2 * Real.pi) k H c → Fiber.CellCurl (2 * Real.pi) k E d →
        ‖H‖ + ‖E‖ ≤ C / (N : ℝ) *
          (‖c - (N : ℂ) • Fiber.cellMaterial one_ne_zero s (blochPeriodic_of_invariant hs) E‖ +
            ‖d - ((N : ℂ) * z) • H‖)) →
      ∀ H E : Fiber.CellL2, ‖H‖ = 1 → ‖E‖ ≤ Emax →
        Fiber.CellCurl (2 * Real.pi) k H ((N : ℂ) • A E) →
        Fiber.CellCurl (2 * Real.pi) k E (((N : ℂ) * z) • H) →
        ∃ H' E' f g : Fiber.CellL2,
          Fiber.CellCurl (2 * Real.pi) 0 H' (A E' + f) ∧
          Fiber.CellCurl (2 * Real.pi) 0 E' (((N : ℂ)^2 * z) • H' + g) ∧
          (1 / 2 : ℝ) ≤ ‖H'‖ ∧ ‖f‖ + ‖g‖ ≤ D / (Real.sqrt (N : ℝ)) ^ 13 := by
  let G := C * collarDerivativeBound
  let D := collarDerivativeBound * G ^ 16 * (1 + Emax)
  have hG : 0 ≤ G := mul_nonneg hC collarDerivativeBound_nonneg
  have hD : 0 ≤ D :=
    mul_nonneg (mul_nonneg collarDerivativeBound_nonneg (pow_nonneg hG 16)) (by linarith)
  refine ⟨D, hD, ?_⟩
  have ht : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun N : ℕ => (G / Real.sqrt (N : ℝ)) ^ 16 * (1 + Emax)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, zero_pow (by decide : (16 : ℕ) ≠ 0), zero_mul] using
      ((tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp ht)).pow 16).mul tendsto_const_nhds
  filter_upwards [(tendsto_order.mp ht').2 (1/2) (by norm_num)] with N hsmall
  intro hN w hw' b s hb hs hbl hsl k z A hseed H E hnormH hnormE hH hE
  let r := Real.sqrt (N : ℝ)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hr : 0 < r := Real.sqrt_pos.mpr hN'
  have hw : 0 < w := inv_pos.mpr hr
  have hsq : r ^ 2 = (N : ℝ) := Real.sq_sqrt hN'.le
  obtain ⟨H', E', f, g, hh, he, hmass, hres⟩ :=
    sharpComposite_periodic_quasimode hw hw' b s hb hs hm hM hbl hsl hN hC hseed hH hE
  have hq : C / (N : ℝ) * (collarDerivativeBound / w) = G / r := by
    change C / (N : ℝ) * (collarDerivativeBound / r⁻¹) = G / r
    rw [← hsq, div_inv_eq_mul]
    dsimp only [G]
    field_simp
  rw [hq, hnormH] at hmass hres
  have hmass' : (1 / 2 : ℝ) ≤ ‖H'‖ := by
    have hs := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hnormE)
      (pow_nonneg (div_nonneg hG hr.le) 16)
    change (G / r)^16 * (1 + Emax) < (1:ℝ) / 2 at hsmall
    linarith
  have hbound : ‖f‖ + ‖g‖ ≤ D / r ^ 15 := by
    apply hres.trans
    rw [show w = r⁻¹ from rfl, div_inv_eq_mul]
    calc
      _ ≤ collarDerivativeBound * r * (G / r) ^ 16 * (1 + Emax) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hnormE)
          (mul_nonneg (mul_nonneg collarDerivativeBound_nonneg hr.le)
            (pow_nonneg (div_nonneg hG hr.le) 16))
      _ = D / r ^ 15 := by
        dsimp only [D]
        field_simp
  have hH' : Fiber.CellCurl (2 * Real.pi) 0 H' (A ((N : ℂ) • E') + f) := by
    rw [map_smul]
    exact hh
  have hE' : Fiber.CellCurl (2 * Real.pi) 0 ((N : ℂ) • E') (((N : ℂ)^2 * z) • H' + (N : ℂ) • g) := by
    have hp := he.smul (N : ℂ)
    rw [smul_add, smul_smul, show (N : ℂ) * ((N : ℂ) * z) = (N : ℂ)^2 * z by ring] at hp
    exact hp
  refine ⟨H', (N : ℂ) • E', f, (N : ℂ) • g, hH', hE', hmass', ?_⟩
  have hnN : ‖(N : ℂ)‖ = (N : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_natCast]
  rw [norm_smul, hnN]
  have hn1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  calc
    _ ≤ (N : ℝ) * (‖f‖ + ‖g‖) := by
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) hn1) (le_refl _)
    _ ≤ (N : ℝ) * (D / r ^ 15) := mul_le_mul_of_nonneg_left hbound hN'.le
    _ = D / r ^ 13 := by rw [← hsq]; field_simp

end Maxwell.CollarSmoothing
