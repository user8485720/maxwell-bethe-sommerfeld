import Maxwell.Statement
import Maxwell.Dilation

/-! # Exact spectrum of a homogeneous positive dielectric -/

noncomputable section
namespace Maxwell
open Set
open scoped BoundedContinuousFunction ContDiff

/-- For any positive spatially homogeneous scalar material the squared-frequency
spectrum is exactly the nonnegative half-line. This checks the spectral convention,
including the threshold zero, directly on the whole-space graph. -/
theorem realSpectrum_constant (a : ℝ) (ha : 0 < a) :
    RealSpectrum (fun _ : Space => a) = Ici (0 : ℝ) := by
  let b : Space →ᵇ ℝ := BoundedContinuousFunction.const Space a
  have hlow (x : Space) : a ≤ b x := le_rfl
  have hun := realSpectrum_unbounded b ha hlow
  obtain ⟨z, hz, hpos⟩ := not_bddAbove_iff.mp hun 0
  have ray : Ioi (0 : ℝ) ⊆ RealSpectrum (fun _ : Space => a) := by
    intro w hw
    change 0 < w at hw
    let d := Real.sqrt (w/z)
    have hd : 0 < d := Real.sqrt_pos.mpr (div_pos hw hpos)
    have he : d ^ 2 * z = w := by
      rw [show d ^ 2 = w / z from Real.sq_sqrt (div_pos hw hpos).le, div_mul_cancel₀ _ hpos.ne']
    have h := (mem_realSpectrum_dilation_iff (fun _ : Space => a) (Units.mk0 d hd.ne') z).2 hz
    change d ^ 2 * z ∈ RealSpectrum (fun _ : Space => a) at h
    rwa [he] at h
  apply le_antisymm
  · intro w hw
    by_contra! hneg
    have hneg' : w < 0 := lt_of_not_ge hneg
    have h := realResolvent_neg_of_uniform_lower_bound b ha hlow (neg_pos.mpr hneg')
    rw [neg_neg] at h
    exact hw h
  · rw [← closure_Ioi (a := (0:ℝ))]
    exact closure_minimal ray (isClosed_realSpectrum _)


/-- Integer compression keeps the unit cell as a spatial period. -/
def integerRescale (n : ℕ) (b : Space →ᵇ ℝ) : Space →ᵇ ℝ :=
  b.compContinuous ⟨fun x => (n : ℝ) • x, continuous_const.smul continuous_id⟩

theorem periodic_integerRescale (n : ℕ) {b : Space →ᵇ ℝ}
    (hb : InvariantUnder latticeTranslate b) : InvariantUnder latticeTranslate (integerRescale n b) := by
  intro m x
  change b ((n : ℝ) • latticeTranslate m x) = b ((n : ℝ) • x)
  have he : (n : ℝ) • latticeTranslate m x =
      latticeTranslate (fun j => (n : ℤ) * m j) ((n : ℝ) • x) := by
    funext i
    simp [latticeTranslate, smul_eq_mul, mul_add]
  rw [he, hb]

/-- Uniform contrast, positivity and unit periodicity survive integer compression. -/
theorem IsDielectric.integerRescale {b : Space →ᵇ ℝ} {α : ℝ} (hb : IsDielectric b α) (n : ℕ) :
    IsDielectric (Maxwell.integerRescale n b) α := by
  refine ⟨periodic_integerRescale n hb.1, fun x => hb.2.1 _, ?_⟩
  apply lt_of_le_of_lt _ hb.2.2
  exact (BoundedContinuousFunction.dist_le dist_nonneg).2 (fun x =>
    BoundedContinuousFunction.dist_coe_le_dist (f := b) (g := BoundedContinuousFunction.const Space 1)
      ((n : ℝ) • x))

/-- The integer-compressed seed retains a vacuum collar, with its width divided by n. -/
theorem SmoothCollarDielectric.integerRescale {b : Space →ᵇ ℝ} (hb : SmoothCollarDielectric b)
    {n : ℕ} (hn : 0 < n) : SmoothCollarDielectric (Maxwell.integerRescale n b) := by
  obtain ⟨hp, hpos, hsm, r, hr, flat⟩ := hb
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : ContDiff ℝ ∞ (fun x : Space => (n : ℝ) • x) := by fun_prop
  refine ⟨periodic_integerRescale n hp, fun x => hpos _, hsm.comp hs,
    r / n, div_pos hr hnr, ?_⟩
  intro x i m hd
  apply flat ((n : ℝ) • x) i ((n : ℤ) * m)
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul, abs_of_pos hnr]
  exact (mul_comm _ _).trans_lt ((lt_div_iff₀ hnr).mp hd)

/-- A single certified scalar seed produces a possibly different dielectric
with a complete gap above any specified energy, at the original contrast. -/
theorem rescaled_seed_gap_above {b : Space →ᵇ ℝ} {α lo hi : ℝ} (hb : IsDielectric b α)
    (hl : 0 < lo) (hw : lo < hi) (hg : Icc lo hi ⊆ (RealSpectrum b)ᶜ) (R : ℝ) :
    ∃ n : ℕ, 0 < n ∧ IsDielectric (integerRescale n b) α ∧
      R < (n : ℝ)^2 * lo ∧ (n : ℝ)^2 * lo < (n : ℝ)^2 * hi ∧
      Icc ((n : ℝ)^2 * lo) ((n : ℝ)^2 * hi) ⊆ (RealSpectrum (integerRescale n b))ᶜ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (R / lo))
  have hone : 1 < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hp : 0 < (n : ℝ) := zero_lt_one.trans hone
  have hn' : 0 < n := by exact_mod_cast hp
  have hsq : 0 < (n : ℝ)^2 := sq_pos_of_pos hp
  have hle : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hone.le)]
  refine ⟨n, hn', hb.integerRescale n, ?_, mul_lt_mul_of_pos_left hw hsq, ?_⟩
  · exact ((div_lt_iff₀ hl).mp ((le_max_right _ _).trans_lt hn)).trans_le
      (mul_le_mul_of_nonneg_right hle hl.le)
  · intro x hx hmem
    change x ∈ RealSpectrum (fun y => b ((n : ℝ) • y)) at hmem
    rw [realSpectrum_dilation b _ hp] at hmem
    obtain ⟨z, hz, rfl⟩ := hmem
    exact hg ⟨(mul_le_mul_iff_right₀ hsq).mp hx.1, (mul_le_mul_iff_right₀ hsq).mp hx.2⟩ hz

end Maxwell
