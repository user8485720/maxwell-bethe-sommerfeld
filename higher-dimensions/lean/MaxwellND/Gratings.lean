import Maxwell.ThinGrating

/-! Actual smooth gratings for the all-dimensional finite cover.
The first period fixes the near-pole cutoff before the regular grating is chosen. -/
noncomputable section
namespace MaxwellND
open scoped BoundedContinuousFunction ContDiff
open Maxwell.Hill

/-- Exact threshold used in the pole cover, with n = D+1 axes. -/
def poleTolerance (D P : ℕ) : ℝ :=
  1 / (128 * ((D:ℝ)+1) * (4 + D + 2*(D:ℝ)^2) * ((P:ℝ)+3)^D)

theorem poleTolerance_pos (D P : ℕ) : 0 < poleTolerance D P := by
  unfold poleTolerance
  positivity

structure GratingStage (v cMin cMax : ℝ) where
  P : ℕ
  hP : 0 < P
  V : ℝ →ᵇ ℝ
  smooth : ContDiff ℝ ∞ (V : ℝ → ℝ)
  period : Function.Periodic (V : ℝ → ℝ) (P : ℝ)
  small : ∀ x, |V x| ≤ v
  width : ℝ
  width_pos : 0 < width
  bands : ClippedBandWidths V hP period cMin cMax 5 width

/-- For every prescribed positive regular budget (which may depend on the
first period), produce actual ordered-band narrowness data from the 1D construction. -/
theorem exists_grating_pair (D : ℕ) {v : ℝ} (hv : 0 < v) (regBudget : ℕ → ℝ)
    (hreg : ∀ P, 0 < regBudget P) :
    ∃ g : GratingStage (v/4) 1 (2*D),
      g.width < poleTolerance D g.P ∧
      ∃ h : GratingStage (v/2) (poleTolerance D g.P) (2*D),
        g.P ∣ h.P ∧ (∀ x, |h.V x - g.V x| ≤ min (v/4) (poleTolerance D g.P)) ∧
        ((h.P:ℝ) + 3)^(D+1)*h.width < regBudget g.P := by
  let Z : ℝ →ᵇ ℝ := BoundedContinuousFunction.const ℝ 0
  let k : ℝ := 128 * ((D:ℝ)+1) * (4 + D + 2*(D:ℝ)^2)
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨P, hP, V, period, w, _, hs, hdist, hw, hbudget, hbands⟩ :=
    exists_thin_grating 1 Nat.one_pos Z contDiff_const (fun _ => rfl)
      (C := 2*D) (R := 5) (ε := v/2) (wstar := 1/k)
      zero_lt_one (by norm_num) (half_pos hv) (by positivity) D
  have hsmall (x : ℝ) : |V x| ≤ v/4 := by
    have h := (BoundedContinuousFunction.dist_coe_le_dist (f := V) (g := Z) x).trans hdist
    change dist (V x) 0 ≤ v/2/2 at h
    rw [Real.dist_eq, sub_zero] at h
    linarith
  let g : GratingStage (v/4) 1 (2*D) := ⟨P,hP,V,hs,period,hsmall,w,hw,hbands⟩
  refine ⟨g, ?_, ?_⟩
  · change w < 1 / (k * ((P:ℝ)+3)^D)
    rw [lt_div_iff₀ (by positivity)]
    have := (lt_div_iff₀ hk).mp hbudget
    linarith only [show w * (k * ((P:ℝ)+3)^D) = (((P:ℝ)+3)^D * w) * k by ring, this]
  · let τ := poleTolerance D P
    let ζ := min (v/4) τ
    have hτ : 0 < τ := poleTolerance_pos D P
    have hζ : 0 < ζ := lt_min (by positivity) hτ
    obtain ⟨Q,hQ,W,periodW,u,hdiv,hsW,hclose,hu,hwidth,hbandsW⟩ :=
      exists_thin_grating P hP V hs period (C := 2*D) (R := 5)
        (ε := 2*ζ) (wstar := regBudget P) hτ (by norm_num) (by positivity) (hreg P) (D+1)
    have close (x : ℝ) : |W x - V x| ≤ ζ := by
      have h := (BoundedContinuousFunction.dist_coe_le_dist (f := W) (g := V) x).trans hclose
      rw [Real.dist_eq] at h
      linarith
    have small (x : ℝ) : |W x| ≤ v/2 := by
      have h := abs_add_le (W x-V x) (V x)
      rw [sub_add_cancel] at h
      linarith [close x, hsmall x, show ζ ≤ v/4 from min_le_left _ _]
    exact ⟨⟨Q,hQ,W,hsW,periodW,small,u,hu,hbandsW⟩, hdiv, close, hwidth⟩
end MaxwellND
