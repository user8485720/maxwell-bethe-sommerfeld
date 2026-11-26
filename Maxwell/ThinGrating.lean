import Maxwell.GratingConstruction
import Maxwell.HillWidth
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Smooth integer-period gratings with arbitrarily thin clipped bands -/

noncomputable section
namespace Maxwell.Hill

open Set Filter MeasureTheory
open scoped BoundedContinuousFunction ContDiff NNReal Topology

/-- Diameters of all Lipschitz fixed-phase discriminant branches after clipping
to the tested energy interval, uniformly for the specified couplings. -/
def ClippedBandWidths (V : ℝ →ᵇ ℝ) {P : ℕ} (hP : 0 < P)
    (hp : Function.Periodic (V : ℝ → ℝ) (P : ℝ)) (c₀ C R w : ℝ) : Prop :=
  ∀ c : ℝ, c₀ ≤ |c| → |c| ≤ C → ∀ (E : ℝ → ℝ) (K : ℝ≥0),
    LipschitzOnWith K E (Icc (-Real.pi) Real.pi) →
    (∀ θ ∈ Icc (-Real.pi) Real.pi,
      couplingDiscriminant V V.continuous (by exact_mod_cast hP) hp (c, E θ) = 2 * Real.cos θ) →
    ∀ a ∈ Icc (-Real.pi) Real.pi, ∀ b ∈ Icc (-Real.pi) Real.pi,
      |clipEnergy R (E b) - clipEnergy R (E a)| ≤ w

private theorem eventually_polynomial_width {L σ B : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (hB : 0 < B) {wstar : ℝ} (hstar : 0 < wstar) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, (L * ((n : ℝ) + 4) + 3) ^ d *
      (B * Real.exp (-((n : ℝ) * σ))) < wstar := by
  let A := 5 * L + 3
  let z (n : ℕ) := (n : ℝ) * σ
  have hz : Tendsto z atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hσ
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp hz).const_mul
    ((A / σ) ^ d * B)
  have hlim' : Tendsto (fun n : ℕ => ((A / σ) ^ d * B) *
      ((z n) ^ d * Real.exp (-(z n)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using hlim
  filter_upwards [hlim'.eventually_lt_const hstar, eventually_ge_atTop (1 : ℕ)] with n hn h1n
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h1n
  have hpoly : L * ((n : ℝ) + 4) + 3 ≤ A * n := by
    dsimp [A]
    nlinarith [mul_nonneg hL.le (sub_nonneg.mpr h1)]
  have heq : A * (n : ℝ) = (A / σ) * z n := by
    dsimp [z]
    field_simp [hσ.ne']
  calc
    _ ≤ (A * (n : ℝ)) ^ d * (B * Real.exp (-((n : ℝ) * σ))) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hpoly d)
        (mul_nonneg hB.le (Real.exp_pos _).le)
    _ = ((A / σ) ^ d * B) * ((z n) ^ d * Real.exp (-(z n))) := by
      rw [heq, mul_pow]
      change (A / σ) ^ d * z n ^ d * (B * Real.exp (-(z n))) = _
      ring
    _ < wstar := hn

set_option maxHeartbeats 1000000 in
/-- Given an integer-period smooth base profile, obtain a nearby smooth profile
whose integer period is a multiple of that base period, and whose clipped
fixed-phase branches are uniformly thin. The width can defeat any prescribed
polynomial in the new period. -/
theorem exists_thin_grating (T : ℕ) (hT : 0 < T) (W : ℝ →ᵇ ℝ)
    (hW : ContDiff ℝ ∞ (W : ℝ → ℝ)) (hpW : Function.Periodic (W : ℝ → ℝ) (T : ℝ))
    {c₀ C R ε wstar : ℝ} (hc₀ : 0 < c₀) (hR : 0 ≤ R) (hε : 0 < ε) (hstar : 0 < wstar)
    (d : ℕ) :
    ∃ (P : ℕ) (hP : 0 < P) (V : ℝ →ᵇ ℝ)
      (hp : Function.Periodic (V : ℝ → ℝ) (P : ℝ)) (w : ℝ),
      T ∣ P ∧ ContDiff ℝ ∞ (V : ℝ → ℝ) ∧ dist V W ≤ ε / 2 ∧ 0 < w ∧
        ((P : ℝ) + 3) ^ d * w < wstar ∧ ClippedBandWidths V hP hp c₀ C R w := by
  let S : Set (ℝ × ℝ) := {p | c₀ ≤ |p.1| ∧ |p.1| ≤ C ∧ |p.2| ≤ R}
  have hclosed : IsClosed S :=
    (isClosed_le continuous_const (continuous_abs.comp continuous_fst)).inter
      ((isClosed_le (continuous_abs.comp continuous_fst) continuous_const).inter
        (isClosed_le (continuous_abs.comp continuous_snd) continuous_const))
  have hbox : S ⊆ Icc (-C, -R) (C, R) := by
    intro p hp
    have hc : -C ≤ p.1 ∧ p.1 ≤ C := abs_le.mp hp.2.1
    have hr : -R ≤ p.2 ∧ p.2 ≤ R := abs_le.mp hp.2.2
    exact ⟨⟨hc.1, hr.1⟩, ⟨hc.2, hr.2⟩⟩
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed hbox
  have hnonzero (p : ℝ × ℝ) (hp : p ∈ S) : p.1 ≠ 0 := by
    intro h
    have hc := hc₀.trans_le hp.1
    simp [h] at hc
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hM (x : ℝ) : |W x| ≤ ‖W‖ := by
    simpa only [Real.norm_eq_abs] using W.norm_coe_le_norm x
  obtain ⟨L, η, H, hL, hη, hH, ⟨D, hD, hDL⟩, hgrating⟩ :=
    exists_current_suppressed_grating hT' hε W hW hpW hM hS hnonzero
      (fun p hp => hp.2.1) (fun p hp => hp.2.2)
  let σ := Real.arcosh (1 + η / 2)
  let B := 4 * Real.pi * H
  have hσ : 0 < σ := Real.arcosh_pos (by linarith)
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨n, hn⟩ := (eventually_polynomial_width hL hσ hB hstar d).exists
  let P : ℕ := T * (D * (n + 4))
  have hP : 0 < P := Nat.mul_pos hT (Nat.mul_pos hD (by omega))
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hP₁ : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P from hP)
  have hP_eq : (P : ℝ) = L * ((n : ℝ) + 4) := by
    simp [P, hDL]
    ring
  have hlarge : 1 ≤ L * ((n : ℝ) + 4) := hP_eq ▸ hP₁
  obtain ⟨U, hU, hpU, hUW, hcurrent⟩ := hgrating n hlarge
  let w := B * Real.exp (-((n : ℝ) * σ))
  have hw : 0 < w := mul_pos hB (Real.exp_pos _)
  have hwidth : ((P : ℝ) + 3) ^ d * w < wstar := by
    rw [hP_eq]
    exact hn
  have hUb (x : ℝ) : ‖U x‖ ≤ ‖W‖ + ε / 2 := by
    rw [Real.norm_eq_abs]
    calc
      _ = |(U x - W x) + W x| := by rw [sub_add_cancel]
      _ ≤ |U x - W x| + |W x| := abs_add_le _ _
      _ ≤ _ := by linarith [hUW x, hM x]
  let V : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup U hU.continuous
    (‖W‖ + ε / 2) hUb
  have hp : Function.Periodic (V : ℝ → ℝ) (P : ℝ) := by
    rw [hP_eq]
    exact hpU
  have hdist : dist V W ≤ ε / 2 :=
    (BoundedContinuousFunction.dist_le (half_pos hε).le).mpr fun x => by
      rw [Real.dist_eq]
      exact hUW x
  refine ⟨P, hP, V, hp, w, ⟨D * (n + 4), rfl⟩, hU, hdist, hw, hwidth, ?_⟩
  intro c hc hC E K hlip hΔ a ha b hb
  let Vc : ℝ → ℝ := fun x => c * V x
  have hVc : Continuous Vc := continuous_const.mul V.continuous
  have hpVc : Function.Periodic Vc (P : ℝ) := fun x => congrArg (c * ·) (hp x)
  have hΔ' (θ : ℝ) (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
      discriminant (hVc.sub (continuous_const (y := E θ)))
        hP' (fun x => congrArg (fun u => u-E θ) (hpVc x)) = 2 * Real.cos θ :=
    hΔ θ hθ
  have hJ (θ : ℝ) (_ : θ ∈ Icc (-Real.pi) Real.pi) (hE : |E θ| ≤ R)
      (y : Solution (fun x => Vc x - E θ)) (hy : PhaseBoundary y (P : ℝ) θ)
      (hm : (∫ x in 0..(P : ℝ), ‖y.u x‖ ^ 2) = 1) :
      |y.current 0| ≤ H * Real.exp (-((n : ℝ) * σ)) := by
    rw [hP_eq] at hy hm
    exact hcurrent (c, E θ) ⟨hc, hC, hE⟩ θ y hy hm 0
  exact clipped_band_width_of_current hP' hR hH.le n Vc hVc hpVc E hlip hΔ' hJ a b ha hb

end Maxwell.Hill
