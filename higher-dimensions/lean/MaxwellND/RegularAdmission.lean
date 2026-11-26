import MaxwellND.RegularCover
import Maxwell.HillIndexCount
import Maxwell.ProfileEnergy
import Maxwell.ThinGrating
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Actual regular admission for thin Hill gratings -/

namespace MaxwellND

open Set Maxwell Hill
open scoped BoundedContinuousFunction
noncomputable section

/-- Signed discriminant roots, the energy sum, and the regular secular equation
assign an admitted energy to a tuple of bounded ordered indices. The references
are the periodic-phase levels of the same physical couplings. -/
theorem regularPoints_admits_of_grating {n P : ℕ} (hP : 0 < P)
    {axes : Fin n → ℝ} {A : Set ℝ} (p : ℝ →ᵇ ℝ)
    (hp : Function.Periodic p (P : ℝ)) {v τ c₀ w D : ℝ}
    (hb : ∀ x, |p x| ≤ v) (hD : 0 ≤ D)
    (hv' : D*v/2 ≤ 1/100) (hvN : (n : ℝ)*(D*v/2) ≤ 1/4)
    (hc₀ : c₀ ≤ τ) (hw : w < 1)
    (hwidth : ClippedBandWidths p hP hp c₀ (2*D) 5 w)
    {t z : ℝ} (ht : t ∈ A) (hz : z ∈ Icc (1 : ℝ) 2)
    (hlower : ∀ i, τ ≤ |regularDenom axes i t|)
    (hupper : ∀ i, |regularDenom axes i t| ≤ D)
    (k μ : Fin n → ℝ)
    (hdisc : ∀ i, couplingDiscriminant p p.continuous
      (by exact_mod_cast hP : (0 : ℝ) < P) hp (-regularDenom axes i t*z, μ i)
        = 2*Real.cos ((P : ℝ)*k i))
    (hsum : (∑ i, μ i) = z)
    (hsecular : (∑ i, μ i / regularDenom axes i t) = 0) :
    letI : Fact ((0 : ℝ) < P) := ⟨by exact_mod_cast hP⟩
    ∃ j : Fin n → Fin (P+3),
      (t,z) ∈ regularPoints axes A w
        (hillRegularReference axes p hp (fun i => (j i : ℕ)) 0) := by
  letI : Fact ((0 : ℝ) < P) := ⟨by exact_mod_cast hP⟩
  have hP' : (0 : ℝ) < P := Fact.out
  have hv : 0 ≤ v := (abs_nonneg (p 0)).trans (hb 0)
  let b : ℝ := D*v/2
  have hB : 0 ≤ b := by dsimp [b]; positivity
  change b ≤ 1/100 at hv'
  change (n : ℝ)*b ≤ 1/4 at hvN
  let d (i : Fin n) : ℝ := -regularDenom axes i t*z
  let V (i : Fin n) : ℝ →ᵇ ℝ := (d i) • p
  let hV (i : Fin n) : Function.Periodic (V i) (P : ℝ) := scaledPotential_periodic p hp (d i)
  have hca (i : Fin n) : c₀ ≤ |d i| := by
    dsimp [d]
    rw [abs_mul, abs_neg, abs_of_nonneg (zero_le_one.trans hz.1)]
    exact hc₀.trans ((hlower i).trans (le_mul_of_one_le_right (abs_nonneg _) hz.1))
  have hcb (i : Fin n) : |d i| ≤ 2*D := by
    dsimp [d]
    rw [abs_mul, abs_neg, abs_of_nonneg (zero_le_one.trans hz.1)]
    exact (mul_le_mul (hupper i) hz.2 (zero_le_one.trans hz.1) hD).trans_eq
      (mul_comm D 2)
  have hpoint (i : Fin n) (x : ℝ) : |V i x| ≤ 4*b := by
    change |d i * p x| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (hcb i) (hb x) (abs_nonneg _) (by positivity)).trans_eq
      (by dsimp [b]; ring)
  have hΔ (i : Fin n) :
      discriminant ((V i).continuous.sub (continuous_const (y := μ i)))
        hP' (fun x => congrArg (fun w => w - μ i) (hV i x)) =
          2*Real.cos ((P : ℝ)*k i) := hdisc i
  have hlo (i : Fin n) : -4*b ≤ μ i := by
    have h := energy_lower_of_discriminant hP' (k i) (V i) (hV i) (hpoint i) (hΔ i)
    linarith
  have hhi (i : Fin n) : μ i ≤ 3 := by
    have hpart := Finset.single_le_sum (s := Finset.univ) (f := fun i => μ i + 4*b)
      (fun j _ => show 0 ≤ μ j + 4*b by linarith [hlo j]) (Finset.mem_univ i)
    rw [Finset.sum_add_distrib, hsum] at hpart
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpart
    linarith [hz.2]
  have hindex (i : Fin n) : ∃ j : Fin (P+3),
      |hillRegularReference axes p hp (fun _ => (j : ℕ)) 0 i t z - μ i| ≤ w := by
    let θ := Real.arccos (Real.cos ((P : ℝ)*k i))
    have hθ : θ ∈ Icc (-Real.pi) Real.pi :=
      ⟨(neg_nonpos.mpr Real.pi_pos.le).trans (Real.arccos_nonneg _), Real.arccos_le_pi _⟩
    have hθ₀ : 0 ≤ θ := Real.arccos_nonneg _
    have hcos : Real.cos θ = Real.cos ((P : ℝ)*k i) :=
      Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)
    obtain ⟨j, hj⟩ := exists_physicalBandPhase_of_discriminant θ (V i) (hV i) (μ i)
      (by rw [hcos]; exact hΔ i)
    have hW : ‖fourierPotential (descendPotential (V i) (hV i))‖ ≤ 4*b := by
      apply (fourierPotential_norm_le _).trans
      apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
      intro x
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
      simpa only [descendPotential_coe, Real.norm_eq_abs] using hpoint i y
    have hk : |(P : ℝ)*(θ/(P : ℝ))| ≤ Real.pi := by
      rw [show (P : ℝ)*(θ/(P : ℝ)) = θ by field_simp [hP'.ne'], abs_of_nonneg hθ₀]
      exact hθ.2
    let S := physicalOrderedSpectrum (V i) (hV i) (θ/(P : ℝ))
    have hthree : S.levels j ≤ 3 := by
      change physicalBandPhase j (V i) (hV i) θ ≤ 3
      rw [hj]
      exact hhi i
    have hjlt := index_lt_period_add_three_of_level_le_three hP hk hv'
      (fourierPotential (descendPotential (V i) (hV i))) hW
      S.basis S.levels S.ordered S.eigen hthree
    obtain ⟨K, hK⟩ := physicalBandPhase_lipschitz j (V i) (hV i)
    have hbranch (φ : ℝ) (_ : φ ∈ Icc (-Real.pi) Real.pi) :
        couplingDiscriminant p p.continuous hP' hp (d i, physicalBandPhase j (V i) (hV i) φ) =
          2*Real.cos φ := physicalBandPhase_discriminant j (V i) (hV i) φ
    have hclip := hwidth (d i) (hca i) (hcb i) (physicalBandPhase j (V i) (hV i)) K hK
      hbranch 0 ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩ θ hθ
    rw [hj] at hclip
    have habs : |μ i| ≤ 3 := abs_le.mpr ⟨by linarith [hlo i], hhi i⟩
    have hclose := abs_sub_le_of_clipEnergy (by norm_num : (0 : ℝ) ≤ 5) habs
      (by linarith : 3+w < 5) hclip
    refine ⟨⟨j, hjlt⟩, ?_⟩
    simpa only [hillRegularReference, d, V, hV, physicalBandPhase, zero_div, abs_sub_comm]
      using hclose
  choose j hj using hindex
  exact ⟨j, ht, hz, μ, hj, hsum, hsecular⟩

end

end MaxwellND
