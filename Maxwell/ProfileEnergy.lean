import Maxwell.ProfileExclusion
import Maxwell.HillFiber
import Maxwell.Cover

/-! # The physical energy window for the three axial Hill levels -/
noncomputable section
open scoped BoundedContinuousFunction InnerProductSpace ContDiff
namespace Maxwell.Hill

/-- The lower bound on a genuine discriminant root follows from nonnegativity
of the kinetic energy on the physical periodic-gauge Fourier domain. -/
theorem energy_lower_of_discriminant {P : ℝ} (hP : 0 < P) (k : ℝ)
    (V : ℝ →ᵇ ℝ) (hp : Function.Periodic (V : ℝ → ℝ) P) {E M : ℝ}
    (hM : ∀ x, |V x| ≤ M) (hΔ : discriminant (V.continuous.sub (continuous_const (y := E)))
      hP (fun x => congrArg (fun w => w-E) (hp x)) = 2*Real.cos (P*k)) : -M ≤ E := by
  letI : Fact (0 < P) := ⟨hP⟩
  let W := fourierPotential (descendPotential V hp)
  have hW : ‖W‖ ≤ M := by
    apply (fourierPotential_norm_le _).trans
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro x
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
    simpa only [descendPotential_coe, Real.norm_eq_abs] using hM t
  obtain ⟨u,hu,he⟩ := fourierEigen_of_discriminant k V hp E hΔ
  have h := shiftedSchrodinger_coercive he
  change (0-‖W‖)*‖u‖^2 ≤ (inner ℂ u ((E : ℂ) • u)).re at h
  rw [inner_smul_right, Complex.re_ofReal_mul, zero_sub,
    show (inner ℂ u u).re = ‖u‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) u] at h
  exact (neg_le_neg hW).trans (le_of_mul_le_mul_right h (sq_pos_of_pos (norm_pos_iff.mpr hu)))

end Maxwell.Hill

namespace Maxwell.Separation.Smooth
open Set

/-- Every positive weak-mode admission at squared frequency z in [1,2] has
three levels in the small low-energy window used in the two-stage construction. -/
theorem profile_hill_level_energy_range {P v z t : ℝ} (hP : 0 < P) (k : X)
    (p : ℝ →ᵇ ℝ) (hp : Function.Periodic (p : ℝ → ℝ) P) (hb : ∀ x, |p x| ≤ v)
    (ht : t ∈ Icc (-1 : ℝ) 1) (hz : z ∈ Icc (1 : ℝ) 2) (μ : X)
    (hd : HillLevels hP k principalAxes t (fun _ s => z*p s) (fun _ => continuous_const.mul p.continuous)
      (fun _ s => congrArg (z * ·) (hp s)) μ) (hsum : (∑ i, μ i) = z) :
    ∀ i, μ i ∈ Icc (-4*v) (2+8*v) := by
  have hv : 0 ≤ v := (abs_nonneg _).trans (hb 0)
  have hA (i : Axis) : |t-principalAxes i| ≤ 2 := by
    have he : (![-1,0,1] : Vector ℝ) 2 = 1 := rfl
    have ha : -1 ≤ principalAxes i ∧ principalAxes i ≤ 1 := by
      fin_cases i <;> norm_num [principalAxes,he]
    exact abs_le.mpr ⟨by linarith [ht.1,ha.2], by linarith [ht.2,ha.1]⟩
  have hlow (i : Axis) : -4*v ≤ μ i := by
    let b := -(t-principalAxes i)*z
    let V : ℝ →ᵇ ℝ := b • p
    have hV (s : ℝ) : V s = -(t-principalAxes i)*(z*p s) := by
      change (-(t-principalAxes i)*z)*p s = _
      ring
    have hVp : Function.Periodic (V : ℝ → ℝ) P := fun s => by simp only [hV, hp s]
    have hq : (fun x => V x - μ i) = (fun x => -(t-principalAxes i)*(z*p x) - μ i) := by
      funext x; rw [hV]
    have hbound (x : ℝ) : |V x| ≤ 4*v := by
      rw [hV, abs_mul, abs_neg, abs_mul, abs_of_nonneg (by linarith [hz.1] : 0 ≤ z)]
      calc
        _ ≤ 2*(2*v) := mul_le_mul (hA i) (mul_le_mul hz.2 (hb x) (abs_nonneg _) (by norm_num))
          (mul_nonneg (by linarith [hz.1]) (abs_nonneg _)) (by norm_num)
        _ = _ := by ring
    have hc := Hill.energy_lower_of_discriminant hP (k i) V hVp hbound (E := μ i)
    apply (show -(4*v) = -4*v by ring) ▸ hc
    have hsame {f g : ℝ → ℝ} (h : f=g) (hf : Continuous f) (hg : Continuous g)
        (hfp : Function.Periodic f P) (hgp : Function.Periodic g P) :
        Hill.discriminant hf hP hfp = Hill.discriminant hg hP hgp := by subst g; rfl
    exact (hsame hq _ _ _ _).trans (hd i)
  rw [Fin.sum_univ_three] at hsum
  intro i
  refine ⟨hlow i, ?_⟩
  fin_cases i
  · change μ 0 ≤ _; linarith [hlow 1,hlow 2,hz.2]
  · change μ 1 ≤ _; linarith [hlow 0,hlow 2,hz.2]
  · change μ 2 ≤ _; linarith [hlow 0,hlow 1,hz.2]

/-- Native squared energies admitted by the separated equations at some physical
quasimomentum in the closed reciprocal box. -/
def profileAdmittedEnergies {P : ℝ} (hP : 0 < P) (p : ℝ →ᵇ ℝ)
    (hp : Function.Periodic (p : ℝ → ℝ) P) : Set ℝ :=
  {z | ∃ k ∈ Bloch.momentumBox P, ∃ t ∈ Icc (-1 : ℝ) 1, SeparatedHillAdmission hP k principalAxes t z
    (fun _ s => z*p s) (fun _ => continuous_const.mul p.continuous) (fun _ s => congrArg (z * ·) (hp s))}

/-- A short interval cover of the true Hill admissions yields a positive-width
whole-space gap for a smooth scalar dielectric at the compressed period. -/
theorem exists_unit_scalar_seed_of_admission_cover {v α : ℝ} {P : ℕ} (hP : 0 < P)
    (hv : 0 < v) (hv' : v ≤ 1/100) (hα : 32*Real.sqrt v < α)
    (p : ℝ →ᵇ ℝ) (hs : ContDiff ℝ ∞ (p : ℝ → ℝ))
    (hp : Function.Periodic (p : ℝ → ℝ) (P : ℝ)) (hb : ∀ x, |p x| ≤ v)
    {ι : Type*} [Fintype ι] (c : Cover.Family ι) (hlen : c.totalLength < 1)
    (hcover : profileAdmittedEnergies (by exact_mod_cast hP : (0:ℝ)<P) p hp ∩ Icc 1 2 ⊆ c.carrier) :
    ∃ (ε : X →ᵇ ℝ) (l r : ℝ), IsDielectric ε α ∧ ContDiff ℝ ∞ (ε : X → ℝ) ∧
      (P:ℝ)^2 < l ∧ l < r ∧ r < 2*(P:ℝ)^2 ∧ ∀ e ∈ Icc l r, RealResolvent ε e := by
  let m := (Fintype.card ι : ℝ)+1
  have hm : 0 < m := by dsimp [m]; positivity
  let d := (1-c.totalLength)/(4*m)
  have hd : 0 < d := div_pos (sub_pos.mpr hlen) (by positivity)
  have hcost : 2*m*d = (1-c.totalLength)/2 := by dsimp [d]; field_simp; ring
  obtain ⟨x,hxl,hxr,hout⟩ := Cover.exists_closed_gap c hd
    (show c.totalLength + 2*m*d < (2:ℝ)-1 by rw [hcost]; linarith) hcover
  obtain ⟨ε,hε,hsm,hres⟩ := exists_unit_scalar_seed_of_profile_hill_exclusion hP hv hv' hα p hs hp hb
    (Z := Icc (x-d) (x+d)) isCompact_Icc (fun z hz => by linarith [hz.1]) fun k hk z hz t ht had =>
      Set.disjoint_left.mp hout hz ⟨k,hk,t,ht,had⟩
  have hP₂ : 0 < (P:ℝ)^2 := by positivity
  refine ⟨ε,(P:ℝ)^2*(x-d),(P:ℝ)^2*(x+d),hε,hsm,?_,?_,?_,?_⟩
  · simpa only [mul_one] using mul_lt_mul_of_pos_left hxl hP₂
  · exact mul_lt_mul_of_pos_left (by linarith) hP₂
  · linarith [mul_lt_mul_of_pos_left hxr hP₂]
  · intro e he
    have hh := hres (e/(P:ℝ)^2) ⟨(le_div_iff₀ hP₂).mpr (by linarith [he.1]),
      (div_le_iff₀ hP₂).mpr (by linarith [he.2])⟩
    rwa [show (P:ℝ)^2*(e/(P:ℝ)^2) = e by field_simp] at hh

end Maxwell.Separation.Smooth
