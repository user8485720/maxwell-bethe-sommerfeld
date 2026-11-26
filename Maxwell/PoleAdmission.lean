import Maxwell.ProfileEnergy
import Maxwell.HillPeriodComparison
import Maxwell.HillIndexCount
import Maxwell.HillBandsPhysical
import Maxwell.HillPotentialComparison
import Maxwell.HillWidth
import Maxwell.TwoStageGrating

/-! # Native low-band references for Maxwell admissions near a pole -/

noncomputable section
namespace Maxwell.Separation.Smooth

open Set
open scoped BoundedContinuousFunction

/-- The original one-dimensional coupling at pole `m` for axis `i`. -/
def poleBandCoupling (m i : Axis) (z : ℝ) : ℝ :=
  -(principalAxes m - principalAxes i) * z

private theorem principalAxes_gap {m i : Axis} (h : i ≠ m) :
    1 ≤ |principalAxes m - principalAxes i| ∧ |principalAxes m - principalAxes i| ≤ 2 := by
  have hlast : principalAxes 2 = 1 := rfl
  fin_cases i <;> fin_cases m
  all_goals first | exact (h rfl).elim | norm_num [principalAxes, hlast]

private theorem near_pole_denominator {t τ : ℝ} {m i : Axis} (hi : i ≠ m)
    (hτ : τ ≤ 1 / 4) (ht : |t - principalAxes m| ≤ τ) :
    3 / 4 ≤ |t - principalAxes i| := by
  have h := abs_add_le (principalAxes m - t) (t - principalAxes i)
  rw [show principalAxes m - t + (t - principalAxes i) = principalAxes m - principalAxes i by ring,
    abs_sub_comm (principalAxes m) t] at h
  linarith [(principalAxes_gap hi).1]

private theorem poleBandCoupling_range {m i : Axis} (hi : i ≠ m) {z : ℝ}
    (hz : z ∈ Icc (1 : ℝ) 2) :
    1 ≤ |poleBandCoupling m i z| ∧ |poleBandCoupling m i z| ≤ 4 := by
  have hgap := principalAxes_gap hi
  rw [poleBandCoupling, abs_mul, abs_neg, abs_of_nonneg (zero_le_one.trans hz.1)]
  refine ⟨by simpa using mul_le_mul hgap.1 hz.1 (by norm_num) (abs_nonneg _), ?_⟩
  calc
    _ ≤ (2 : ℝ) * 2 := mul_le_mul hgap.2 hz.2 (zero_le_one.trans hz.1) (by norm_num)
    _ = 4 := by norm_num

private theorem pole_axial_of_admission_relation {μ : X} {z t τ : ℝ} {m : Axis}
    (hτ : τ ≤ 1 / 4) (ht : |t - principalAxes m| ≤ τ)
    (hμ : ∀ i, |μ i| ≤ 21 / 8)
    (hrel : ((∀ i, t ≠ principalAxes i) ∧ ∑ i, μ i / (t - principalAxes i) = 0) ∨
      ∃ i : Axis, t = principalAxes i ∧ μ i = 0 ∧
        (∑ j ∈ Finset.univ.erase i, μ j) = z) :
    |μ m| ≤ 7 * τ := by
  have hτ₀ := (abs_nonneg _).trans ht
  let i : Axis := m.succAbove 0
  let j : Axis := m.succAbove 1
  have hi : i ≠ m := m.succAbove_ne 0
  have hj : j ≠ m := m.succAbove_ne 1
  rcases hrel with ⟨hn, hs⟩ | ⟨p, hp, hzero, _⟩
  · have hpoly : μ m * (t - principalAxes i) * (t - principalAxes j) +
        μ i * (t - principalAxes m) * (t - principalAxes j) +
        μ j * (t - principalAxes m) * (t - principalAxes i) = 0 := by
      rw [Fin.sum_univ_succAbove _ m, Fin.sum_univ_two] at hs
      change μ m / (t - principalAxes m) +
        (μ i / (t - principalAxes i) + μ j / (t - principalAxes j)) = 0 at hs
      field_simp [sub_ne_zero.mpr (hn m), sub_ne_zero.mpr (hn i), sub_ne_zero.mpr (hn j)] at hs
      linear_combination hs
    exact pole_axial_bound hτ₀ hpoly ht (near_pole_denominator hi hτ ht)
      (near_pole_denominator hj hτ ht) (hμ i) (hμ j)
  · have hp' : p = m := by
      by_contra hne
      have hbound := near_pole_denominator hne hτ ht
      rw [hp, sub_self, abs_zero] at hbound
      norm_num at hbound
    subst p
    rw [hzero, abs_zero]
    positivity

private theorem discriminant_congr_coefficient {P : ℝ} (hP : 0 < P) {q q' : ℝ → ℝ}
    (h : q = q') (hq : Continuous q) (hq' : Continuous q')
    (hp : Function.Periodic q P) (hp' : Function.Periodic q' P) :
    Hill.discriminant hq hP hp = Hill.discriminant hq' hP hp' := by
  subst q'
  rfl

/-- Near a pole, an admitted Maxwell energy is close to the sum of two native
zero-phase reference levels. The input band function uses coupling, physical
phase and ordered index, with all native closed-band energies below three
represented by the first `T+3` entries. -/
theorem pole_reference_from_native_levels {T : ℕ} {P : ℝ}
    (hT : 0 < T) (hP : 0 < P) {n : ℕ} (hn : 0 < n) (hPT : P = (n : ℝ) * (T : ℝ))
    (V W : ℝ →ᵇ ℝ) (hV : Function.Periodic V (T : ℝ)) (hW : Function.Periodic W P)
    {v w τ ζ : ℝ} (hv : v ≤ 1 / 100) (hWbound : ∀ x, |W x| ≤ v)
    (hclose : ∀ x, |W x - V x| ≤ ζ) (hw : 0 ≤ w) (hτ : τ ≤ 1 / 4)
    (hwindow : 2 + 8 * v + (2 * v * τ + 4 * ζ) + w < 3)
    (band : ℝ → ℝ → ℕ → ℝ)
    (hfind : ∀ c, 1 ≤ |c| → |c| ≤ 4 → ∀ F : ℝ, F ≤ 3 →
      |Hill.energyDiscriminant (c • V : ℝ →ᵇ ℝ).continuous
        (by exact_mod_cast hT : (0 : ℝ) < (T : ℝ)) (Hill.scaledPotential_periodic V hV c) F| ≤ 2 →
        ∃ θ ∈ Icc 0 Real.pi, ∃ j : Fin (T + 3), band c θ j = F)
    (hwidth : ∀ c, 1 ≤ |c| → |c| ≤ 4 → ∀ θ ∈ Icc 0 Real.pi, ∀ j,
      |Hill.clipEnergy 3 (band c θ j) - Hill.clipEnergy 3 (band c 0 j)| ≤ w)
    (k : X) {m : Axis} {z t : ℝ} (hz : z ∈ Icc (1 : ℝ) 2) (ht : t ∈ Icc (-1 : ℝ) 1)
    (htnear : |t - principalAxes m| ≤ τ)
    (had : SeparatedHillAdmission hP k principalAxes t z
      (fun _ s => z * W s) (fun _ => continuous_const.mul W.continuous)
      (fun _ s => congrArg (z * ·) (hW s))) :
    ∃ j₁ j₂ : Fin (T + 3),
      |z - (band (poleBandCoupling m (m.succAbove 0) z) 0 j₁ +
        band (poleBandCoupling m (m.succAbove 1) z) 0 j₂)| ≤ poleError w v τ ζ := by
  obtain ⟨μ, hlevels, hsum, hrel⟩ := had
  have hT' : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hv₀ : 0 ≤ v := (abs_nonneg _).trans (hWbound 0)
  have hτ₀ : 0 ≤ τ := (abs_nonneg _).trans htnear
  have hζ₀ : 0 ≤ ζ := (abs_nonneg _).trans (hclose 0)
  have hμ := profile_hill_level_energy_range hP k W hW hWbound ht hz μ hlevels hsum
  have haxial := pole_axial_of_admission_relation hτ htnear
    (fun i => pole_uniform_energy hv (hμ i).1 (hμ i).2) hrel
  have href (i : Axis) (hi : i ≠ m) : ∃ j : Fin (T + 3),
      |μ i - band (poleBandCoupling m i z) 0 j| ≤ w + 2 * v * τ + 4 * ζ := by
    let c := poleBandCoupling m i z
    let c' := -(t - principalAxes i) * z
    have hc : 1 ≤ |c| ∧ |c| ≤ 4 := poleBandCoupling_range hi hz
    have hdelta (x : ℝ) : |(c • V : ℝ →ᵇ ℝ) x - (c' • W : ℝ →ᵇ ℝ) x| ≤
        2 * v * τ + 4 * ζ := by
      rw [abs_sub_comm]
      change |c' * W x - c * V x| ≤ _
      have hz' : |-z| ≤ 2 := by rw [abs_neg, abs_of_nonneg (by linarith [hz.1])]; exact hz.2
      have hchange : |(t - principalAxes i) - (principalAxes m - principalAxes i)| ≤ τ := by
        convert htnear using 2
        ring
      have h := pole_potential_perturbation (z := -z) hz' hchange (principalAxes_gap hi).2
        (hWbound x) (hclose x)
      have hc' : (-z) * (t - principalAxes i) = c' := by dsimp [c']; ring
      have hc₀ : (-z) * (principalAxes m - principalAxes i) = c := by
        dsimp [c, poleBandCoupling]
        ring
      simpa only [hc', hc₀] using h
    have hq : (fun x => (c' • W : ℝ →ᵇ ℝ) x - μ i) =
        (fun x => -(t - principalAxes i) * (z * W x) - μ i) := by
      funext x
      change c' * W x - μ i = _
      dsimp [c']
      ring
    have hΔ : Hill.energyDiscriminant (c' • W : ℝ →ᵇ ℝ).continuous hP
        (Hill.scaledPotential_periodic W hW c') (μ i) = 2 * Real.cos (P * k i) := by
      unfold Hill.energyDiscriminant
      exact (discriminant_congr_coefficient hP hq _ _ _ _).trans (hlevels i)
    have hroot := (Hill.abs_le_two_iff_exists_cos _).2 ⟨P * k i, hΔ⟩
    obtain ⟨F, hF, hFnative⟩ := Hill.exists_native_discriminant_near_of_superperiod_bound
      hT' hP hn hPT (c • V) (c' • W)
      (Hill.scaledPotential_periodic V hV c) (Hill.scaledPotential_periodic W hW c') hdelta hroot
    have hF₁ : -3 + w < F := by
      linarith [(hμ i).1, (abs_le.mp hF).1]
    have hF₂ : F < 3 - w := by
      linarith [(hμ i).2, (abs_le.mp hF).2]
    obtain ⟨θ, hθ, j, hj⟩ := hfind c hc.1 hc.2 F (by linarith) hFnative
    have hclipped := hwidth c hc.1 hc.2 θ hθ j
    rw [hj] at hclipped
    have habs : |F| < 3 - w := abs_lt.mpr ⟨by linarith, hF₂⟩
    have hdist := Hill.abs_sub_le_of_clipEnergy (by norm_num : (0 : ℝ) ≤ 3) le_rfl
      (by linarith only [habs] : |F| + w < 3) hclipped
    have hnear := abs_add_le (μ i - F) (F - band c 0 j)
    rw [show μ i - F + (F - band c 0 j) = μ i - band c 0 j by ring,
      abs_sub_comm (μ i) F] at hnear
    exact ⟨j, by linarith⟩
  obtain ⟨j₁, hj₁⟩ := href (m.succAbove 0) (m.succAbove_ne 0)
  obtain ⟨j₂, hj₂⟩ := href (m.succAbove 1) (m.succAbove_ne 1)
  rw [Fin.sum_univ_succAbove _ m, Fin.sum_univ_two, ← add_assoc] at hsum
  exact ⟨j₁, j₂, pole_reference_residual hsum.symm haxial hj₁ hj₂⟩

end Maxwell.Separation.Smooth

namespace Maxwell.Hill

open Set
open scoped BoundedContinuousFunction

/-- A native discriminant root in the low-energy window occurs among the first
`T+3` physical ordered levels, after choosing a phase in `[0,π]`. -/
theorem exists_native_low_band_index {T : ℕ} (hT : 0 < T) [Fact (0 < (T : ℝ))]
    (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V (T : ℝ)) {v F : ℝ} (hv : v ≤ 1 / 100)
    (hVbound : ∀ x, |V x| ≤ 4 * v) (hF : F ≤ 3)
    (hroot : |energyDiscriminant V.continuous (Fact.out : 0 < (T : ℝ)) hV F| ≤ 2) :
    ∃ θ ∈ Icc 0 Real.pi, ∃ j : Fin (T + 3),
      physicalBandLevel j V hV (θ / (T : ℝ)) = F := by
  let D := energyDiscriminant V.continuous (Fact.out : 0 < (T : ℝ)) hV F
  let θ := Real.arccos (D / 2)
  let k := θ / (T : ℝ)
  have hθ : θ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hT' : (0 : ℝ) < T := Fact.out
  have hTk : (T : ℝ) * k = θ := by dsimp only [k]; field_simp
  have hk : |(T : ℝ) * k| ≤ Real.pi := by rw [hTk, abs_of_nonneg hθ.1]; exact hθ.2
  have hΔ : D = 2 * Real.cos ((T : ℝ) * k) := by
    obtain ⟨hl, hh⟩ := abs_le.mp hroot
    change -2 ≤ D at hl
    change D ≤ 2 at hh
    rw [hTk, show θ = Real.arccos (D / 2) from rfl,
      Real.cos_arccos (by linarith) (by linarith)]
    ring
  obtain ⟨j, hj⟩ := exists_physicalBandLevel_of_discriminant k V hV F hΔ
  have hnorm : ‖fourierPotential (descendPotential V hV)‖ ≤ 4 * v := by
    apply (fourierPotential_norm_le _).trans
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    simpa only [descendPotential_coe, Real.norm_eq_abs] using hVbound x
  let S := physicalOrderedSpectrum V hV k
  have hle : S.levels j ≤ 3 := hj.le.trans hF
  have hcount := index_lt_period_add_three_of_level_le_three hT hk hv _
    hnorm S.basis S.levels S.ordered S.eigen hle
  exact ⟨θ, hθ, ⟨j, hcount⟩, hj⟩

end Maxwell.Hill

namespace Maxwell.Separation.Smooth

open Set
open scoped BoundedContinuousFunction

/-- The ordered native zero-quasimomentum reference at a pole. -/
def poleReferenceEnergy {T : ℝ} [Fact (0 < T)] (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V T)
    (m i : Axis) (z : ℝ) (j : ℕ) : ℝ :=
  Hill.physicalBandLevel j (poleBandCoupling m i z • V)
    (Hill.scaledPotential_periodic V hV (poleBandCoupling m i z)) 0

/-- A near-pole admission of the final superperiodic grating is within
`poleError` of a pair of original, native, zero-phase ordered levels. -/
theorem pole_admission_of_clipped_native_bands {T : ℕ} (hT : 0 < T) [Fact (0 < (T : ℝ))]
    {P : ℝ} (hP : 0 < P) {n : ℕ} (hn : 0 < n) (hPT : P = (n : ℝ) * (T : ℝ))
    (V W : ℝ →ᵇ ℝ) (hV : Function.Periodic V (T : ℝ)) (hW : Function.Periodic W P)
    {v w τ ζ : ℝ} (hv : v ≤ 1 / 100) (hVbound : ∀ x, |V x| ≤ v) (hWbound : ∀ x, |W x| ≤ v)
    (hclose : ∀ x, |W x - V x| ≤ ζ) (hw : 0 ≤ w) (hτ : τ ≤ 1 / 4)
    (hwindow : 2 + 8 * v + (2 * v * τ + 4 * ζ) + w < 3)
    (hwidth : ∀ c, 1 ≤ |c| → |c| ≤ 4 → ∀ θ ∈ Icc 0 Real.pi, ∀ j,
      |Hill.clipEnergy 3 (Hill.physicalBandLevel j (c • V)
        (Hill.scaledPotential_periodic V hV c) (θ / (T : ℝ))) -
      Hill.clipEnergy 3 (Hill.physicalBandLevel j (c • V)
        (Hill.scaledPotential_periodic V hV c) 0)| ≤ w)
    (k : X) {m : Axis} {z t : ℝ} (hz : z ∈ Icc (1 : ℝ) 2) (ht : t ∈ Icc (-1 : ℝ) 1)
    (htnear : |t - principalAxes m| ≤ τ)
    (had : SeparatedHillAdmission hP k principalAxes t z
      (fun _ s => z * W s) (fun _ => continuous_const.mul W.continuous)
      (fun _ s => congrArg (z * ·) (hW s))) :
    ∃ j₁ j₂ : Fin (T + 3),
      |z - (poleReferenceEnergy V hV m (m.succAbove 0) z j₁ +
        poleReferenceEnergy V hV m (m.succAbove 1) z j₂)| ≤ poleError w v τ ζ := by
  let band (c θ : ℝ) (j : ℕ) :=
    Hill.physicalBandLevel j (c • V) (Hill.scaledPotential_periodic V hV c) (θ / (T : ℝ))
  have hfind (c : ℝ) (_lc : 1 ≤ |c|) (hc : |c| ≤ 4) (F : ℝ) (hF : F ≤ 3)
      (hroot : |Hill.energyDiscriminant (c • V : ℝ →ᵇ ℝ).continuous
        (Fact.out : 0 < (T : ℝ)) (Hill.scaledPotential_periodic V hV c) F| ≤ 2) :
      ∃ θ ∈ Icc 0 Real.pi, ∃ j : Fin (T + 3), band c θ j = F := by
    apply Hill.exists_native_low_band_index hT (c • V) (Hill.scaledPotential_periodic V hV c) hv _ hF hroot
    intro x
    change |c * V x| ≤ _
    rw [abs_mul]
    exact mul_le_mul hc (hVbound x) (abs_nonneg _) (by norm_num)
  have hzero (c : ℝ) (j : ℕ) :
      band c 0 j = Hill.physicalBandLevel j (c • V) (Hill.scaledPotential_periodic V hV c) 0 := by
    simp only [band, zero_div]
  have hwidth' : ∀ c, 1 ≤ |c| → |c| ≤ 4 → ∀ θ ∈ Icc 0 Real.pi, ∀ j,
      |Hill.clipEnergy 3 (band c θ j) - Hill.clipEnergy 3 (band c 0 j)| ≤ w := by
    intro c h₁ h₂ θ hθ j
    rw [hzero]
    exact hwidth c h₁ h₂ θ hθ j
  obtain ⟨j₁, j₂, hj⟩ := pole_reference_from_native_levels hT hP hn hPT V W hV hW hv
    hWbound hclose hw hτ hwindow band hfind hwidth' k hz ht htnear had
  exact ⟨j₁, j₂, by simpa only [hzero, poleReferenceEnergy] using hj⟩

/-- The two original zero-phase reference levels indexed by a pole and a
pair of native low-band indices. -/
def poleReferenceSum {T : ℕ} [Fact (0 < (T : ℝ))] (V : ℝ →ᵇ ℝ)
    (hV : Function.Periodic V (T : ℝ)) (q : PoleBandIndex (T + 3)) (z : ℝ) : ℝ :=
  poleReferenceEnergy V hV q.1 (q.1.succAbove 0) z q.2.1 +
    poleReferenceEnergy V hV q.1 (q.1.succAbove 1) z q.2.2

/-- The pole cover may use the full residual sublevel set for each reference sum. -/
def poleReferenceSet {T : ℕ} [Fact (0 < (T : ℝ))] (V : ℝ →ᵇ ℝ)
    (hV : Function.Periodic V (T : ℝ)) (w v τ ζ : ℝ) (q : PoleBandIndex (T + 3)) : Set ℝ :=
  {z | |z - poleReferenceSum V hV q z| ≤ poleError w v τ ζ}

private theorem pole_axis_gap_sum (m : Axis) :
    |principalAxes m - principalAxes (m.succAbove 0)| +
    |principalAxes m - principalAxes (m.succAbove 1)| ≤ 3 := by
  have hzero : principalAxes 0 = -1 := rfl
  have hone : principalAxes 1 = 0 := rfl
  have htwo : principalAxes 2 = 1 := rfl
  fin_cases m
  · change |principalAxes 0 - principalAxes 1| + |principalAxes 0 - principalAxes 2| ≤ 3
    norm_num [hzero, hone, htwo]
  · change |principalAxes 1 - principalAxes 0| + |principalAxes 1 - principalAxes 2| ≤ 3
    norm_num [hzero, hone, htwo]
  · change |principalAxes 2 - principalAxes 0| + |principalAxes 2 - principalAxes 1| ≤ 3
    norm_num [hzero, hone, htwo]

/-- Changing the energy argument changes the two-level pole reference by at
most `3*v` times the energy change. -/
theorem poleReferenceSum_abs_sub_le {T : ℕ} [Fact (0 < (T : ℝ))]
    (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V (T : ℝ)) {v : ℝ}
    (hVbound : ∀ x, |V x| ≤ v) (q : PoleBandIndex (T + 3)) (z z' : ℝ) :
    |poleReferenceSum V hV q z - poleReferenceSum V hV q z'| ≤ 3 * v * |z - z'| := by
  let m := q.1
  let i := m.succAbove 0
  let j := m.succAbove 1
  let x (e : ℝ) := poleReferenceEnergy V hV m i e q.2.1
  let y (e : ℝ) := poleReferenceEnergy V hV m j e q.2.2
  have hscale (a : Axis) (n : ℕ) :
      |poleReferenceEnergy V hV m a z n - poleReferenceEnergy V hV m a z' n| ≤
      |principalAxes m - principalAxes a| * v * |z - z'| := by
    have h := Hill.physicalBandLevel_scaled_abs_sub_le n V hV 0
      (poleBandCoupling m a z') (poleBandCoupling m a z) hVbound
    change |poleReferenceEnergy V hV m a z n - poleReferenceEnergy V hV m a z' n| ≤ _ at h
    rw [show poleBandCoupling m a z - poleBandCoupling m a z' =
      -(principalAxes m - principalAxes a) * (z - z') by unfold poleBandCoupling; ring,
      abs_mul, abs_neg] at h
    exact h.trans_eq (by ring)
  have hv : 0 ≤ v := (abs_nonneg _).trans (hVbound 0)
  change |x z + y z - (x z' + y z')| ≤ _
  rw [show x z + y z - (x z' + y z') = (x z - x z') + (y z - y z') by ring]
  calc
    _ ≤ |x z - x z'| + |y z - y z'| := abs_add_le _ _
    _ ≤ |principalAxes m - principalAxes i| * v * |z - z'| +
        |principalAxes m - principalAxes j| * v * |z - z'| :=
      add_le_add (hscale i q.2.1) (hscale j q.2.2)
    _ = (|principalAxes m - principalAxes i| + |principalAxes m - principalAxes j|) *
        v * |z - z'| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pole_axis_gap_sum m) hv) (abs_nonneg _)

/-- The first-stage parameter budget puts both folded levels a full band width
inside the clipping window. -/
theorem pole_clipping_margin_of_budget {b : ℕ} (hb : 0 < b) {v w τ ζ : ℝ}
    (hv : v ≤ 1 / 100) (hw : 0 ≤ w)
    (hτ : τ = 1 / (8192 * (b : ℝ) ^ 2)) (hζ : ζ ≤ τ)
    (hwidth : (b : ℝ)^2 * w < 1 / 1024) :
    τ ≤ 1 / 4 ∧ 2 + 8 * v + (2 * v * τ + 4 * ζ) + w < 3 := by
  have hb₁ : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb₂ : (1 : ℝ) ≤ (b : ℝ)^2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hb₁ 2
  have hτ₀ : 0 ≤ τ := by rw [hτ]; positivity
  have hτ₁ : τ ≤ 1 / 8192 := by
    rw [hτ]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  have hw₁ : w < 1 / 1024 := by
    exact lt_of_le_of_lt (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb₂ hw) hwidth
  have hprod : v * τ ≤ (1 / 100 : ℝ) * (1 / 8192) :=
    mul_le_mul hv hτ₁ hτ₀ (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- The thin-grating width hypothesis assigns every near-pole admission to a
member of the finite family of native pole residual sets. -/
theorem pole_mem_referenceSet_of_admission {T : ℕ} (hT : 0 < T) [Fact (0 < (T : ℝ))]
    {P : ℝ} (hP : 0 < P) {n : ℕ} (hn : 0 < n) (hPT : P = (n : ℝ) * (T : ℝ))
    (V W : ℝ →ᵇ ℝ) (hV : Function.Periodic V (T : ℝ)) (hW : Function.Periodic W P)
    {v w τ ζ : ℝ} (hv : v ≤ 1 / 100) (hVbound : ∀ x, |V x| ≤ v) (hWbound : ∀ x, |W x| ≤ v)
    (hclose : ∀ x, |W x - V x| ≤ ζ) (hw : 0 ≤ w) (hτ : τ ≤ 1 / 4)
    (hwindow : 2 + 8 * v + (2 * v * τ + 4 * ζ) + w < 3)
    (hwidth : Hill.ClippedBandWidths V hT hV 1 4 5 w)
    (k : X) {m : Axis} {z t : ℝ} (hz : z ∈ Icc (1 : ℝ) 2) (ht : t ∈ Icc (-1 : ℝ) 1)
    (htnear : |t - principalAxes m| ≤ τ)
    (had : SeparatedHillAdmission hP k principalAxes t z
      (fun _ s => z * W s) (fun _ => continuous_const.mul W.continuous)
      (fun _ s => congrArg (z * ·) (hW s))) :
    ∃ q : PoleBandIndex (T + 3), z ∈ poleReferenceSet V hV w v τ ζ q := by
  have hwidth₃ := hwidth.smaller_window (r := 3) (by norm_num) (by norm_num)
  have hwidth' (c : ℝ) (hc : 1 ≤ |c|) (hc' : |c| ≤ 4) (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi)
      (j : ℕ) :
      |Hill.clipEnergy 3 (Hill.physicalBandLevel j (c • V)
        (Hill.scaledPotential_periodic V hV c) (θ / (T : ℝ))) -
      Hill.clipEnergy 3 (Hill.physicalBandLevel j (c • V)
        (Hill.scaledPotential_periodic V hV c) 0)| ≤ w := by
    let U := c • V
    let hU := Hill.scaledPotential_periodic V hV c
    let E := Hill.physicalBandPhase j U hU
    obtain ⟨K, hK⟩ := Hill.physicalBandPhase_lipschitz j U hU
    have hT' : (0 : ℝ) < (T : ℝ) := Fact.out
    have hbranch (s : ℝ) (_ : s ∈ Icc (-Real.pi) Real.pi) :
        Hill.couplingDiscriminant V V.continuous hT' hV (c, E s) = 2 * Real.cos s :=
      Hill.physicalBandPhase_discriminant j U hU s
    have hzero : (0 : ℝ) ∈ Icc (-Real.pi) Real.pi :=
      ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩
    have hθ' : θ ∈ Icc (-Real.pi) Real.pi := ⟨hzero.1.trans hθ.1, hθ.2⟩
    simpa only [E, Hill.physicalBandPhase, zero_div] using
      hwidth₃ c hc hc' E K hK hbranch 0 hzero θ hθ'
  obtain ⟨j₁, j₂, h⟩ := pole_admission_of_clipped_native_bands hT hP hn hPT V W hV hW
    hv hVbound hWbound hclose hw hτ hwindow hwidth' k hz ht htnear had
  exact ⟨(m, j₁, j₂), h⟩

end Maxwell.Separation.Smooth
