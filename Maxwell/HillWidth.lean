import Maxwell.GratingODE
import Maxwell.HillBand

/-! # From the current of physical Bloch modes to width of clipped bands -/
noncomputable section
namespace Maxwell.Hill
open Set Filter MeasureTheory
open scoped Topology NNReal

def clipEnergy (R e : ℝ) : ℝ := max (-R) (min R e)

theorem clipEnergy_lipschitz (R : ℝ) : LipschitzWith 1 (clipEnergy R) :=
  (LipschitzWith.id.const_min R).const_max (-R)

/-- An interior band energy forces the reference energy to be inside the clipping
window as soon as the clipped diameter is smaller than the remaining margin. -/
theorem abs_sub_le_of_clipEnergy {R B w x y : ℝ} (_hR : 0 ≤ R) (hx : |x| ≤ B)
    (hgap : B+w < R) (h : |clipEnergy R x - clipEnergy R y| ≤ w) : |x-y| ≤ w := by
  have hw : 0 ≤ w := (abs_nonneg _).trans h
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  have he : clipEnergy R x = x := by
    simp only [clipEnergy, min_eq_right (by linarith : x ≤ R), max_eq_right (by linarith : -R ≤ x)]
  rw [he] at h
  have hy := abs_le.mp h
  by_cases hlow : y ≤ -R
  · have hval : clipEnergy R y = -R := max_eq_left ((min_le_right _ _).trans hlow)
    rw [hval] at hy; linarith
  by_cases hhigh : R ≤ y
  · have hval : clipEnergy R y = R := by simp [clipEnergy, min_eq_left hhigh, max_eq_right (by linarith : -R ≤ R)]
    rw [hval] at hy; linarith
  simpa only [clipEnergy, min_eq_right (le_of_not_ge hhigh), max_eq_right (le_of_not_ge hlow)] using h

/-- A uniform current estimate for normalized modes in the tested energy
window bounds the diameter of every clipped fixed-phase discriminant branch. -/
theorem clipped_band_width_of_current {P R H η : ℝ} (hP : 0 < P) (hR : 0 ≤ R)
    (hH : 0 ≤ H) (n : ℕ) (V : ℝ → ℝ) (hV : Continuous V) (hp : Function.Periodic V P)
    (E : ℝ → ℝ) {K : ℝ≥0} (hlip : LipschitzOnWith K E (Icc (-Real.pi) Real.pi))
    (hΔ : ∀ θ ∈ Icc (-Real.pi) Real.pi, discriminant (hV.sub (continuous_const (y := E θ)))
      hP (fun x => congrArg (fun w => w-E θ) (hp x)) = 2*Real.cos θ)
    (hJ : ∀ θ ∈ Icc (-Real.pi) Real.pi, |E θ| ≤ R →
      ∀ y : Solution (fun x => V x-E θ), PhaseBoundary y P θ →
      (∫ x in 0..P, ‖y.u x‖^2) = 1 → |y.current 0| ≤ H*Real.exp (-(n*η)))
    (a b : ℝ) (ha : a ∈ Icc (-Real.pi) Real.pi) (hb : b ∈ Icc (-Real.pi) Real.pi) :
    |clipEnergy R (E b) - clipEnergy R (E a)| ≤ 4*Real.pi*H*Real.exp (-(n*η)) := by
  let f := clipEnergy R ∘ E
  have hc : LipschitzOnWith K f (Icc (-Real.pi) Real.pi) := by
    simpa only [one_mul] using (clipEnergy_lipschitz R).comp_lipschitzOnWith hlip
  apply Grating.band_width f H η n hH a b ha hb hc
  filter_upwards [volume.ae_ne (-Real.pi), volume.ae_ne Real.pi, volume.ae_ne (0:ℝ)]
    with θ hleft hright hzero hθ
  have hθl := lt_of_le_of_ne hθ.1 hleft.symm
  have hθr := lt_of_le_of_ne hθ.2 hright
  have hin := Icc_mem_nhds hθl hθr
  have hcont := hlip.continuousOn.continuousAt hin
  have hbound : 0 ≤ 2*H*Real.exp (-(n*η)) := by positivity
  by_cases hlo : E θ ≤ -R
  · have hmin : IsLocalMin f θ := Filter.Eventually.of_forall fun x => by
      change max (-R) (min R (E θ)) ≤ max (-R) (min R (E x))
      rw [max_eq_left ((min_le_right _ _).trans hlo)]
      exact le_max_left _ _
    simpa only [hmin.deriv_eq_zero, abs_zero] using hbound
  by_cases hhi : R ≤ E θ
  · have hmax : IsLocalMax f θ := Filter.Eventually.of_forall fun x => by
      change max (-R) (min R (E x)) ≤ max (-R) (min R (E θ))
      rw [min_eq_left hhi, max_eq_right (by linarith : -R ≤ R)]
      exact max_le (by linarith) (min_le_left _ _)
    simpa only [hmax.deriv_eq_zero, abs_zero] using hbound
  have hinside : E θ ∈ Ioo (-R) R := ⟨lt_of_not_ge hlo,lt_of_not_ge hhi⟩
  have hnear : f =ᶠ[𝓝 θ] E := by
    filter_upwards [hcont (Ioo_mem_nhds hinside.1 hinside.2)] with x hx
    change max (-R) (min R (E x)) = E x
    rw [min_eq_right hx.2.le, max_eq_right hx.1.le]
  have hz : (phaseMultiplier θ).im ≠ 0 := by
    rw [phaseMultiplier, Complex.exp_ofReal_mul_I_im]
    exact fun h => hzero ((Real.sin_eq_zero_iff_of_lt_of_lt hθl hθr).mp h)
  obtain ⟨y,hy,hm,hder⟩ := exists_normalized_phase_derivative hV hP hp hθ
    (hlip.continuousOn θ hθ) hΔ hz
  have hj := hJ θ hθ (abs_le.mpr ⟨hinside.1.le,hinside.2.le⟩) y hy hm
  rw [hnear.deriv_eq, ((hder 0).hasDerivAt hin).deriv, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

end Maxwell.Hill
