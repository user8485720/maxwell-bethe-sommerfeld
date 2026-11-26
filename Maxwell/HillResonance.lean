import Maxwell.HillBand
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # The density of superperiodic Hill modes

For a continuous real periodic potential, the energy discriminant is continuous.
A nonreal fixed-phase fiber is locally isolated by Green's identity and continuity
of the Cauchy data. Rational phases therefore supply superperiodic real solutions
at energies arbitrarily close to a closed-band energy.
-/

noncomputable section

namespace Maxwell.Hill

open Matrix Set Filter
open scoped Interval Topology

private theorem energyPeriodic {V : ℝ → ℝ} {T : ℝ} (hp : Function.Periodic V T)
    (E : ℝ) : Function.Periodic (fun x => V x - E) T :=
  fun x => congrArg (fun r => r - E) (hp x)

/-- The discriminant at energy `E` for the coefficient `V - E`. -/
def energyDiscriminant {V : ℝ → ℝ} {T : ℝ} (hV : Continuous V) (hT : 0 < T)
    (hp : Function.Periodic V T) (E : ℝ) : ℝ :=
  discriminant (hV.sub continuous_const) hT (energyPeriodic hp E)

private def energyPair {V : ℝ → ℝ} {T : ℝ} (hV : Continuous V) (hT : 0 < T)
    (hp : Function.Periodic V T) (E : ℝ) : BasisPair (fun x => V x - E) :=
  (exists_normalized_pair (hV.sub continuous_const) hT (energyPeriodic hp E)).choose

private theorem energyPair_normalized {V : ℝ → ℝ} {T : ℝ}
    (hV : Continuous V) (hT : 0 < T) (hp : Function.Periodic V T) (E : ℝ) :
    (energyPair hV hT hp E).state 0 = 1 :=
  (exists_normalized_pair (hV.sub continuous_const) hT (energyPeriodic hp E)).choose_spec

private theorem energyDiscriminant_eq_trace {V : ℝ → ℝ} {T : ℝ}
    (hV : Continuous V) (hT : 0 < T) (hp : Function.Periodic V T) (E : ℝ) :
    energyDiscriminant hV hT hp E = ((energyPair hV hT hp E).state T).trace := rfl

private theorem energyCauchy_continuous {V : ℝ → ℝ} {T : ℝ}
    (hV : Continuous V) (hT : 0 < T) (hp : Function.Periodic V T) (w : Vec) :
    Continuous (fun E => cauchyPair (fromData (energyPair hV hT hp E) w) T) := by
  have hi : (fun E => cauchyPair (fromData (energyPair hV hT hp E) w) 0) =
      fun _ => (w 0, w 1) := by
    funext E
    have he : (fromData (energyPair hV hT hp E) w).state 0 = w := by
      simp [fromData_state, energyPair_normalized]
    exact Prod.ext
      (by simpa [cauchyPair, Solution.state] using congrFun he 0)
      (by simpa [cauchyPair, Solution.state] using congrFun he 1)
  apply continuous_iff_continuousAt.mpr
  intro E
  rw [← continuousWithinAt_univ]
  exact cauchyPair_continuousWithin hV (fun F => fromData (energyPair hV hT hp F) w)
    continuousWithinAt_id (hi ▸ continuousWithinAt_const) ⟨hT.le, le_rfl⟩

/-- The Hill discriminant is continuous in energy. -/
theorem continuous_energyDiscriminant {V : ℝ → ℝ} {T : ℝ}
    (hV : Continuous V) (hT : 0 < T) (hp : Function.Periodic V T) :
    Continuous (energyDiscriminant hV hT hp) := by
  change Continuous (fun E => ((energyPair hV hT hp E).state T).trace)
  simp only [Matrix.trace_fin_two]
  change Continuous (fun E => (energyPair hV hT hp E).u T + (energyPair hV hT hp E).dv T)
  apply Continuous.add
  · simpa [cauchyPair, fromData] using
      Complex.continuous_re.comp (energyCauchy_continuous hV hT hp ![1, 0]).fst
  · simpa [cauchyPair, fromData] using
      Complex.continuous_re.comp (energyCauchy_continuous hV hT hp ![0, 1]).snd

/-- In a nonreal phase fiber, each energy is isolated from the other energies of that fiber. -/
private theorem eventually_fixed_phase_eq {V : ℝ → ℝ} {T E θ : ℝ}
    (hV : Continuous V) (hT : 0 < T) (hp : Function.Periodic V T)
    (hE : energyDiscriminant hV hT hp E = 2 * Real.cos θ)
    (hz : (phaseMultiplier θ).im ≠ 0) :
    ∀ᶠ F in 𝓝 E, energyDiscriminant hV hT hp F = 2 * Real.cos θ → F = E := by
  let S := energyPair hV hT hp
  let w := fun F => phaseChart ((S F).state T) (phaseMultiplier θ)
  let y := fun F => fromData (S F) (w F)
  have hi (F : ℝ) : (y F).state 0 = w F := by
    simp [y, S, fromData_state, energyPair_normalized]
  have hb (F : ℝ) (hF : energyDiscriminant hV hT hp F = 2 * Real.cos θ) :
      PhaseBoundary (y F) T θ := by
    apply (phaseBoundary_iff_state _ _ _).mpr
    rw [hi, show (y F).state T = complexify ((S F).state T) *ᵥ w F from fromData_state _ _ _]
    apply phaseChart_mulVec
    apply (multiplier_iff_bloch_solution (S F) (energyPair_normalized hV hT hp F)
      T (energyPeriodic hp F) _).mpr
    apply (fixed_phase_criterion (S F) (energyPair_normalized hV hT hp F)
      T (energyPeriodic hp F) θ).mp
    simpa only [energyDiscriminant_eq_trace, S] using hF
  have hdata : Continuous (fun F => cauchyPair (y F) 0) := by
    have hcu : (fun F => (y F).u 0) = fun F => ((S F).v T : ℂ) := by
      funext F
      simpa [w, phaseChart, Solution.state, Maxwell.Grating.SolutionPair.state] using
        congrFun (hi F) 0
    have hcdu : (fun F => (y F).du 0) = fun F => phaseMultiplier θ - ((S F).u T : ℂ) := by
      funext F
      simpa [w, phaseChart, Solution.state, Maxwell.Grating.SolutionPair.state] using
        congrFun (hi F) 1
    change Continuous (fun F => ((y F).u 0, (y F).du 0))
    apply Continuous.prodMk
    · rw [hcu]
      simpa [S, cauchyPair, fromData] using
        (energyCauchy_continuous hV hT hp ![0, 1]).fst
    · rw [hcdu]
      apply continuous_const.sub
      simpa [S, cauchyPair, fromData] using
        (energyCauchy_continuous hV hT hp ![1, 0]).fst
  have hcon : ContinuousAt (fun F => cellOverlap T (y E) (y F)) E := by
    rw [← continuousWithinAt_univ]
    exact overlap_continuousWithin hT.le hV y continuousWithinAt_id hdata.continuousWithinAt
  have hy₀ : (y E).state 0 ≠ 0 := by
    rw [hi]
    exact phaseChart_ne_zero _ hz
  have hself : cellOverlap T (y E) (y E) ≠ 0 := by
    rw [cellOverlap_self]
    exact_mod_cast (cellMass_pos hT (y E) hy₀).ne'
  have hnear : ∀ᶠ F in 𝓝 E, cellOverlap T (y E) (y F) ≠ 0 :=
    hcon.eventually_ne hself
  filter_upwards [hnear] with F hFne
  intro hF
  have hg := green_phase_identity (y E) (y F) (hb E hE) (hb F hF)
  rw [phase_conj_mul_self, sub_self, neg_zero, zero_mul] at hg
  exact sub_eq_zero.mp (by exact_mod_cast (mul_eq_zero.mp hg).resolve_right hFne)

private theorem arccos_trace {r : ℝ} (hr : |r| ≤ 2) :
    r = 2 * Real.cos (Real.arccos (r / 2)) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hr
  rw [Real.cos_arccos (by linarith) (by linarith)]
  ring

private theorem phaseMultiplier_rat_pow (r : ℚ) :
    phaseMultiplier ((r : ℝ) * (2 * Real.pi)) ^ r.den = 1 := by
  unfold phaseMultiplier
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_int_mul_two_pi_mul_I r.num using 2
  push_cast
  rw [Rat.cast_def]
  have hd : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  field_simp

private theorem nearby_root_of_unity_phase {V : ℝ → ℝ} {T E ε : ℝ}
    (hV : Continuous V) (hT : 0 < T) (hp : Function.Periodic V T) (hε : 0 < ε)
    (hE : |energyDiscriminant hV hT hp E| ≤ 2) :
    ∃ F : ℝ, |F - E| < ε ∧ ∃ θ : ℝ, ∃ n : ℕ, 0 < n ∧
      energyDiscriminant hV hT hp F = 2 * Real.cos θ ∧ phaseMultiplier θ ^ n = 1 := by
  let Δ := energyDiscriminant hV hT hp
  let p := fun F => Real.arccos (Δ F / 2) / (2 * Real.pi)
  rcases hE.lt_or_eq with hstrict | hedge
  · have hcos := arccos_trace hstrict.le
    have hsin : (phaseMultiplier (Real.arccos (Δ E / 2))).im ≠ 0 := by
      obtain ⟨hl, hu⟩ := abs_lt.mp hstrict
      rw [phaseMultiplier, Complex.exp_ofReal_mul_I_im]
      exact (Real.sin_pos_of_pos_of_lt_pi
        (Real.arccos_pos.mpr (by linarith))
        ((Real.arccos_lt_arccos le_rfl (show -1 < Δ E / 2 by linarith)
          (by linarith)).trans_eq Real.arccos_neg_one)).ne'
    have hlocal := eventually_fixed_phase_eq hV hT hp hcos hsin
    have hband : ∀ᶠ F in 𝓝 E, |Δ F| < 2 :=
      ((continuous_energyDiscriminant hV hT hp).abs.continuousAt).eventually_lt
        continuousAt_const hstrict
    obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp (hlocal.and hband)
    let B := E + min δ ε / 2
    have hstep : 0 < min δ ε / 2 := half_pos (lt_min hδ hε)
    have hleft : E < B := by dsimp [B]; linarith
    have hright (F : ℝ) (hF : F ∈ Icc E B) : |F-E| < min δ ε := by
      rw [abs_of_nonneg (sub_nonneg.mpr hF.1)]
      have hb := hF.2
      change F ≤ E + min δ ε / 2 at hb
      linarith
    have hnb (F : ℝ) (hF : F ∈ Icc E B) := hnear (show dist F E < δ by
      rw [Real.dist_eq]
      exact (hright F hF).trans_le (min_le_left _ _))
    have hphase (F : ℝ) (hF : F ∈ Icc E B) :
        Δ F = 2 * Real.cos (p F * (2 * Real.pi)) := by
      have he : p F * (2 * Real.pi) = Real.arccos (Δ F / 2) := by
        dsimp [p]
        exact div_mul_cancel₀ _ Real.two_pi_pos.ne'
      rw [he]
      exact arccos_trace (hnb F hF).2.le
    have hphne : p E ≠ p B := by
      intro he
      have hBB : B ∈ Icc E B := ⟨hleft.le, le_rfl⟩
      have hBE := (hnb B hBB).1 (by
        have he' := hphase B hBB
        rw [← he] at he'
        have he'' : p E * (2 * Real.pi) = Real.arccos (Δ E / 2) :=
          div_mul_cancel₀ _ Real.two_pi_pos.ne'
        rwa [he''] at he')
      exact hleft.ne hBE.symm
    have hpc : Continuous p :=
      (Real.continuous_arccos.comp
        ((continuous_energyDiscriminant hV hT hp).div_const 2)).div_const _
    obtain ⟨r, hr₀, hr₁⟩ := exists_rat_btwn (min_lt_max.mpr hphne)
    have hr : (r : ℝ) ∈ [[p E, p B]] := ⟨hr₀.le, hr₁.le⟩
    obtain ⟨F, hF, hrF⟩ := intermediate_value_uIcc (a := E) (b := B) hpc.continuousOn hr
    rw [uIcc_of_le hleft.le] at hF
    refine ⟨F, (hright F hF).trans_le (min_le_right _ _),
      (r : ℝ) * (2 * Real.pi), r.den, r.den_pos, ?_, phaseMultiplier_rat_pow r⟩
    rw [← hrF]
    exact hphase F hF
  · rcases eq_or_eq_neg_of_abs_eq hedge with hplus | hminus
    · exact ⟨E, by simpa, 0, 1, by norm_num, by simpa using hplus,
        by simp [phaseMultiplier]⟩
    · exact ⟨E, by simpa, Real.pi, 2, by norm_num, by simpa using hminus,
        by simp [phaseMultiplier, Complex.exp_pi_mul_I]⟩

private theorem real_periodic_mode_of_phase {q : ℝ → ℝ} {T θ : ℝ} {n : ℕ}
    (y : Solution q) (hy : y.state 0 ≠ 0)
    (hphase : ∀ x, y.state (x + T) = phaseMultiplier θ • y.state x)
    (hn : phaseMultiplier θ ^ n = 1) :
    ∃ u du : ℝ → ℝ, (u 0 ≠ 0 ∨ du 0 ≠ 0) ∧
      Function.Periodic u ((n : ℝ) * T) ∧ Function.Periodic du ((n : ℝ) * T) ∧
      (∀ x, HasDerivAt u (du x) x) ∧ (∀ x, HasDerivAt du (q x * u x) x) := by
  have hpow (k : ℕ) (x : ℝ) :
      y.state (x + (k : ℝ) * T) = phaseMultiplier θ ^ k • y.state x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hphase, ih, smul_smul, pow_succ']
  obtain ⟨l, hl⟩ : ∃ l : ℂ →L[ℝ] ℝ, l (y.u 0) ≠ 0 ∨ l (y.du 0) ≠ 0 := by
    by_contra! h
    have hre := h Complex.reCLM
    have him := h Complex.imCLM
    apply hy
    have hu : y.u 0 = 0 := Complex.ext (by simpa using hre.1) (by simpa using him.1)
    have hdu : y.du 0 = 0 := Complex.ext (by simpa using hre.2) (by simpa using him.2)
    ext i
    fin_cases i <;> simp [Solution.state, hu, hdu]
  refine ⟨fun x => l (y.u x), fun x => l (y.du x), hl, ?_, ?_, ?_, ?_⟩
  · intro x
    have h := hpow n x
    rw [hn, one_smul] at h
    exact congrArg l (by simpa [Solution.state] using congrFun h 0)
  · intro x
    have h := hpow n x
    rw [hn, one_smul] at h
    exact congrArg l (by simpa [Solution.state] using congrFun h 1)
  · intro x
    exact l.hasFDerivAt.comp_hasDerivAt x (y.hu x)
  · intro x
    have h := l.hasFDerivAt.comp_hasDerivAt x (y.hdu x)
    change HasDerivAt (fun t => l (y.du t)) (l (q x • y.u x)) x at h
    rw [map_smul] at h
    exact h

/-- Every closed-band energy is arbitrarily close to an energy with a nonzero
real mode periodic over a positive integer number of base cells. -/
theorem exists_nearby_real_periodic_mode {V : ℝ → ℝ} {T E ε : ℝ}
    (hV : Continuous V) (hT : 0 < T) (hp : Function.Periodic V T) (hε : 0 < ε)
    (hE : |energyDiscriminant hV hT hp E| ≤ 2) :
    ∃ F : ℝ, |F - E| < ε ∧ ∃ n : ℕ, 0 < n ∧
      ∃ u du : ℝ → ℝ, (u 0 ≠ 0 ∨ du 0 ≠ 0) ∧
        Function.Periodic u ((n : ℝ) * T) ∧ Function.Periodic du ((n : ℝ) * T) ∧
        (∀ x, HasDerivAt u (du x) x) ∧
        (∀ x, HasDerivAt du ((V x - F) * u x) x) := by
  obtain ⟨F, hF, θ, n, hn, hcos, hpow⟩ := nearby_root_of_unity_phase hV hT hp hε hE
  obtain ⟨y, hy, hphase⟩ :=
    (fixed_phase_of_continuous_criterion (hV.sub (continuous_const (y := F))) hT
      (energyPeriodic hp F) θ).mp hcos
  exact ⟨F, hF, n, hn, real_periodic_mode_of_phase y hy hphase hpow⟩

end Maxwell.Hill
