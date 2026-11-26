import Maxwell.RegularAdmission
import Maxwell.HillPotentialComparison
import Maxwell.HillIndexCount
import Maxwell.ThinGrating
import Maxwell.ProfileEnergy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Physical reference levels for regular admission

Canonical physical Hill levels supply the comparison laws. A genuine
separated mode determines a low ordered index in each axis. A thin clipped
band makes its zero-phase reference level close to the admitted axial energy.
-/

noncomputable section

namespace Maxwell.Separation.Smooth

open Set Hill
open scoped BoundedContinuousFunction

/-- The signed physical coupling in each principal axis. -/
def physicalAxisCoupling (t z : ℝ) (i : Axis) : ℝ :=
  -principalDenominator t i * z

/-- The canonical ordered reference at a specified physical momentum in each axis. -/
def physicalReferenceLevel {P : ℝ} [Fact (0 < P)] (p : ℝ →ᵇ ℝ)
    (hp : Function.Periodic p P) (j : Axis → ℕ) (k : Axis → ℝ)
    (i : Axis) (t z : ℝ) : ℝ :=
  physicalBandLevel (j i) (physicalAxisCoupling t z i • p)
    (scaledPotential_periodic p hp (physicalAxisCoupling t z i)) (k i)

private theorem physicalBandLevel_congr {P : ℝ} [Fact (0 < P)] {V W : ℝ →ᵇ ℝ}
    (h : V = W) (hV : Function.Periodic V P) (hW : Function.Periodic W P)
    (j : ℕ) (k : ℝ) :
    physicalBandLevel j V hV k = physicalBandLevel j W hW k := by
  subst W
  rfl

/-- Physical ordered levels obey the shift and ratio comparisons used in a
regular chamber, including at eigenvalue crossings. -/
theorem physicalReferenceLevel_comparison {P : ℝ} [Fact (0 < P)]
    (p : ℝ →ᵇ ℝ) (hp : Function.Periodic p P) {v : ℝ} (hb : ∀ x, |p x| ≤ v)
    (j : Axis → ℕ) (k : Axis → ℝ) : RegularBandComparison v (physicalReferenceLevel p hp j k) := by
  constructor
  · intro i t u z hz
    have h := physicalBandLevel_scaled_abs_sub_le (j i) p hp (k i)
      (physicalAxisCoupling t z i) (physicalAxisCoupling u z i) hb
    change |physicalReferenceLevel p hp j k i u z - physicalReferenceLevel p hp j k i t z| ≤ _ at h
    rw [show physicalAxisCoupling u z i - physicalAxisCoupling t z i = -(u-t)*z by
      unfold physicalAxisCoupling principalDenominator; ring, abs_mul, abs_neg,
      abs_of_nonneg (zero_le_one.trans hz.1)] at h
    exact h.trans_eq (by ring)
  · intro i t z z'
    have h := physicalBandLevel_scaled_abs_sub_le (j i) p hp (k i)
      (physicalAxisCoupling t z i) (physicalAxisCoupling t z' i) hb
    change |physicalReferenceLevel p hp j k i t z' - physicalReferenceLevel p hp j k i t z| ≤ _ at h
    rw [show physicalAxisCoupling t z' i - physicalAxisCoupling t z i =
      -principalDenominator t i * (z'-z) by unfold physicalAxisCoupling; ring,
      abs_mul, abs_neg] at h
    exact h.trans_eq (by ring)
  · intro i t u z htu _ hprod
    let V : ℝ →ᵇ ℝ := (-z) • p
    let hV : Function.Periodic V P := scaledPotential_periodic p hp (-z)
    have hd : principalDenominator t i ≤ principalDenominator u i := by
      unfold principalDenominator
      linarith
    have hsign : 0 < principalDenominator t i ∨ principalDenominator u i < 0 := by
      rcases mul_pos_iff.mp hprod with hh | hh
      · exact Or.inl hh.1
      · exact Or.inr hh.2
    have hr := physicalBandLevel_scaled_ratio_antitone (j i) V hV (k i) hd hsign
    have heq (r : ℝ) : physicalBandLevel (j i) (principalDenominator r i • V)
        (scaledPotential_periodic V hV (principalDenominator r i)) (k i) =
        physicalReferenceLevel p hp j k i r z := by
      unfold physicalReferenceLevel
      apply physicalBandLevel_congr
      dsimp [V]
      rw [smul_smul, show principalDenominator r i * -z = physicalAxisCoupling r z i by
        unfold physicalAxisCoupling; ring]
    rwa [heq u, heq t] at hr

/-- The regular estimate package for the canonical physical reference triple. -/
theorem physicalRegularFiber_estimates {P : ℝ} [Fact (0 < P)] (p : ℝ →ᵇ ℝ)
    (hp : Function.Periodic p P) {v τ w : ℝ} (hb : ∀ x, |p x| ≤ v)
    (hv' : v ≤ 1/100) (hτ : 0 < τ) (hw : w < 1/12) (c : Fin 2)
    (j : Axis → ℕ) (k : Axis → ℝ) :
    (regularFiber τ w c (physicalReferenceLevel p hp j k)).Estimates v τ w :=
  regularFiber_estimates ((abs_nonneg (p 0)).trans (hb 0)) hv' hτ hw
    (physicalReferenceLevel_comparison p hp hb j k)

private theorem discriminant_congr {P : ℝ} (hP : 0 < P) {q r : ℝ → ℝ} (h : q = r)
    (hq : Continuous q) (hr : Continuous r) (hqp : Function.Periodic q P)
    (hrp : Function.Periodic r P) : discriminant hq hP hqp = discriminant hr hP hrp := by
  subst r
  rfl

/-- A genuine regular admission is assigned to a triple of indices strictly
below `P + 3` and to its regular fiber with zero-phase reference energies. -/
theorem regularFiber_admits_of_profile {P : ℕ} (hP : 0 < P)
    (p : ℝ →ᵇ ℝ) (hp : Function.Periodic p (P : ℝ)) {v τ c₀ w : ℝ}
    (hb : ∀ x, |p x| ≤ v) (hv' : v ≤ 1/100) (hτ : 0 < τ) (hc₀ : c₀ ≤ τ)
    (hw : w < 1/12) (hwidth : ClippedBandWidths p hP hp c₀ 4 5 w)
    {c : Fin 2} {t z : ℝ} (ht : t ∈ regularChamber τ c) (hz : z ∈ Icc (1 : ℝ) 2)
    (k : X)
    (ha : SeparatedHillAdmission (by exact_mod_cast hP : (0 : ℝ) < P) k principalAxes t z
      (fun _ s => z * p s) (fun _ => continuous_const.mul p.continuous)
      (fun _ s => congrArg (z * ·) (hp s))) :
    letI : Fact ((0 : ℝ) < (P : ℝ)) := ⟨by exact_mod_cast hP⟩
    ∃ j : Axis → Fin (P + 3),
      (t,z) ∈ (regularFiber τ w c (physicalReferenceLevel p hp (fun i => (j i : ℕ)) 0)).points := by
  letI : Fact ((0 : ℝ) < (P : ℝ)) := ⟨by exact_mod_cast hP⟩
  have hP' : (0 : ℝ) < (P : ℝ) := Fact.out
  obtain ⟨μ, hlevels, hsum, hreg | hpole⟩ := ha
  swap
  · obtain ⟨m, hm, -⟩ := hpole
    have hn := hτ.trans_le (regularChamber_denom_lower hτ.le ht m)
    simp [principalDenominator, hm] at hn
  have hμ := profile_hill_level_energy_range hP' k p hp hb
    (regularChamber_mem_Icc hτ.le ht) hz μ hlevels hsum
  have hindex (i : Axis) : ∃ j : Fin (P + 3),
      |μ i - physicalBandLevel j (physicalAxisCoupling t z i • p)
        (scaledPotential_periodic p hp (physicalAxisCoupling t z i)) 0| ≤ w := by
    let d := physicalAxisCoupling t z i
    let V : ℝ →ᵇ ℝ := d • p
    let hV : Function.Periodic V (P : ℝ) := scaledPotential_periodic p hp d
    let θ := Real.arccos (Real.cos ((P : ℝ) * k i))
    have hθ : θ ∈ Icc (-Real.pi) Real.pi :=
      ⟨(neg_nonpos.mpr Real.pi_pos.le).trans (Real.arccos_nonneg _), Real.arccos_le_pi _⟩
    have hθ₀ : 0 ≤ θ := Real.arccos_nonneg _
    have hcos : Real.cos θ = Real.cos ((P : ℝ) * k i) :=
      Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)
    have hcoeff : (fun x : ℝ => V x - μ i) =
        (fun x : ℝ => -(t - principalAxes i) * (z * p x) - μ i) := by
      funext x
      change d * p x - μ i = _
      unfold d physicalAxisCoupling principalDenominator
      ring
    have hdisc : discriminant (V.continuous.sub continuous_const :
        Continuous (fun x => V x - μ i)) hP' (fun x => by simp only [hV x]) = 2 * Real.cos θ := by
      rw [discriminant_congr hP' hcoeff _ (by fun_prop) _
        (fun x => by simp only [hp x]), hcos]
      exact hlevels i
    obtain ⟨j, hj⟩ := exists_physicalBandPhase_of_discriminant θ V hV (μ i) hdisc
    have hca : c₀ ≤ |d| := by
      change c₀ ≤ |-(principalDenominator t i) * z|
      rw [abs_mul, abs_neg, abs_of_nonneg (zero_le_one.trans hz.1)]
      exact hc₀.trans ((regularChamber_denom_lower hτ.le ht i).trans
        (le_mul_of_one_le_right (abs_nonneg _) hz.1))
    have hcb : |d| ≤ 4 := by
      change |-(principalDenominator t i) * z| ≤ 4
      rw [abs_mul, abs_neg, abs_of_nonneg (zero_le_one.trans hz.1)]
      exact (mul_le_mul
        (principalDenominator_abs_le_two (regularChamber_mem_Icc hτ.le ht) i)
        hz.2 (zero_le_one.trans hz.1) (by norm_num)).trans_eq (by norm_num)
    have hW : ‖fourierPotential (descendPotential V hV)‖ ≤ 4*v := by
      apply (fourierPotential_norm_le _).trans
      apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
      intro x
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [descendPotential_coe, Real.norm_eq_abs]
      change |d * p s| ≤ 4*v
      rw [abs_mul]
      exact mul_le_mul hcb (hb s) (abs_nonneg _) (by norm_num)
    have hk : |(P : ℝ) * (θ / (P : ℝ))| ≤ Real.pi := by
      rw [show (P : ℝ) * (θ / (P : ℝ)) = θ by field_simp [hP'.ne'],
        abs_of_nonneg hθ₀]
      exact hθ.2
    let S := physicalOrderedSpectrum V hV (θ / (P : ℝ))
    have hthree : S.levels j ≤ 3 := by
      change physicalBandPhase j V hV θ ≤ 3
      rw [hj]
      linarith [(hμ i).2]
    have hjlt := index_lt_period_add_three_of_level_le_three hP hk hv'
      (fourierPotential (descendPotential V hV)) hW S.basis S.levels S.ordered S.eigen hthree
    obtain ⟨K, hK⟩ := physicalBandPhase_lipschitz j V hV
    have hbranch (φ : ℝ) (_ : φ ∈ Icc (-Real.pi) Real.pi) :
        couplingDiscriminant p p.continuous hP' hp (d, physicalBandPhase j V hV φ) =
          2 * Real.cos φ := physicalBandPhase_discriminant j V hV φ
    have hclip := hwidth d hca hcb (physicalBandPhase j V hV) K hK hbranch
      0 ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩ θ hθ
    rw [hj] at hclip
    have habs : |μ i| ≤ 21/8 := pole_uniform_energy hv' (hμ i).1 (hμ i).2
    have hclose := abs_sub_le_of_clipEnergy (by norm_num : (0 : ℝ) ≤ 5) habs
      (by linarith : 21/8 + w < 5) hclip
    exact ⟨⟨j,hjlt⟩, by simpa only [physicalBandPhase, zero_div] using hclose⟩
  choose j hj using hindex
  exact ⟨j, ht, hz, μ, hj, hsum, hreg.2⟩

end Maxwell.Separation.Smooth
