import Maxwell.HillExistence
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Bloch phase and current for the scalar Hill equation -/

noncomputable section

namespace Maxwell.Hill

open Matrix ComplexConjugate Set Filter
open scoped NNReal Topology

/-- The unit multiplier for phase θ. -/
def phaseMultiplier (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

/-- Conserved current of a classical solution of a real Hill equation. -/
def Solution.current {q : ℝ → ℝ} (y : Solution q) (x : ℝ) : ℝ :=
  (conj (y.u x) * y.du x).im

/-- The two scalar boundary conditions on the periodic cell. -/
def PhaseBoundary {q : ℝ → ℝ} (y : Solution q) (T θ : ℝ) : Prop :=
  y.u T = phaseMultiplier θ * y.u 0 ∧ y.du T = phaseMultiplier θ * y.du 0

/-- Cell overlap of two solutions at possibly different energies. -/
def cellOverlap {q q' : ℝ → ℝ} (T : ℝ) (y : Solution q) (z : Solution q') : ℂ :=
  ∫ x in 0..T, conj (y.u x) * z.u x

theorem cellOverlap_self {q : ℝ → ℝ} (T : ℝ) (y : Solution q) :
    cellOverlap T y y = ((∫ x in 0..T, ‖y.u x‖ ^ 2) : ℝ) := by
  have h (x : ℝ) : conj (y.u x) * y.u x = ((‖y.u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [cellOverlap, h, intervalIntegral.integral_ofReal]

private def mixedBoundary {q q' : ℝ → ℝ} (y : Solution q) (z : Solution q') (x : ℝ) : ℂ :=
  conj (y.u x) * z.du x - conj (y.du x) * z.u x

private theorem hasDerivAt_mixedBoundary {q q' : ℝ → ℝ}
    (y : Solution q) (z : Solution q') (x : ℝ) :
    HasDerivAt (mixedBoundary y z)
      (((q' x - q x : ℝ) : ℂ) * (conj (y.u x) * z.u x)) x := by
  have h₁ : HasDerivAt (fun t => conj (y.u t)) (conj (y.du x)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x (y.hu x)
  have h₂ : HasDerivAt (fun t => conj (y.du t)) (conj ((q x : ℂ) * y.u x)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x (y.hdu x)
  have h := (h₁.mul (z.hdu x)).sub (h₂.mul (z.hu x))
  convert h using 1
  simp only [Complex.ofReal_sub, map_mul, Complex.conj_ofReal]
  ring

theorem Solution.current_conserved {q : ℝ → ℝ} (y : Solution q) (x t : ℝ) :
    y.current x = y.current t := by
  have hd (s : ℝ) : HasDerivAt (mixedBoundary y y) 0 s := by
    simpa using hasDerivAt_mixedBoundary y y s
  have h := is_const_of_deriv_eq_zero
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) x t
  have him := congrArg Complex.im h
  simp [mixedBoundary, Complex.sub_im, Complex.mul_im, Solution.current] at him ⊢
  linarith

/-- Green's identity for two Bloch solutions at different energies and phases. -/
theorem green_phase_identity {V : ℝ → ℝ} {E F T θ φ : ℝ}
    (y : Solution (fun x => V x - E)) (z : Solution (fun x => V x - F))
    (hy : PhaseBoundary y T θ) (hz : PhaseBoundary z T φ) :
    ((F-E : ℝ) : ℂ) * cellOverlap T y z =
      -(conj (phaseMultiplier θ) * phaseMultiplier φ - 1) * mixedBoundary y z 0 := by
  let f := fun x => conj (y.u x) * z.u x
  have hc : Continuous f := Complex.continuous_conj.comp
    (continuous_iff_continuousAt.mpr (fun x => (y.hu x).continuousAt)) |>.mul
      (continuous_iff_continuousAt.mpr (fun x => (z.hu x).continuousAt))
  have hd (x : ℝ) :
      HasDerivAt (mixedBoundary y z) (((E-F : ℝ) : ℂ) * f x) x := by
    simpa [f, show V x - F - (V x - E) = E - F by ring] using
      hasDerivAt_mixedBoundary y z x
  have hGreen := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) ((continuous_const.mul hc).intervalIntegrable 0 T)
  have hEnd : mixedBoundary y z T =
      (conj (phaseMultiplier θ) * phaseMultiplier φ) * mixedBoundary y z 0 := by
    unfold mixedBoundary
    rw [hy.1, hy.2, hz.1, hz.2, map_mul, map_mul]
    ring
  rw [intervalIntegral.integral_const_mul, hEnd] at hGreen
  change ((F-E : ℝ) : ℂ) * (∫ x in 0..T, f x) = _
  push_cast at hGreen ⊢
  linear_combination -hGreen

theorem phase_conj_mul_self (θ : ℝ) :
    conj (phaseMultiplier θ) * phaseMultiplier θ = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast (show ‖phaseMultiplier θ‖ ^ 2 = 1 by
    rw [phaseMultiplier, Complex.norm_exp_ofReal_mul_I, one_pow])

private theorem phase_difference_hasDerivAt (θ : ℝ) :
    HasDerivAt (fun φ => conj (phaseMultiplier θ) * phaseMultiplier φ - 1) Complex.I θ := by
  have he := (((hasDerivAt_id (θ : ℂ)).mul_const Complex.I).cexp).comp_ofReal (z := θ)
  have h := (he.const_mul (conj (phaseMultiplier θ))).sub_const 1
  convert h using 1
  change Complex.I = conj (phaseMultiplier θ) * (phaseMultiplier θ * (1 * Complex.I))
  rw [one_mul, ← mul_assoc, phase_conj_mul_self, one_mul]

private theorem mixedBoundary_self {q : ℝ → ℝ} (y : Solution q) (x : ℝ) :
    mixedBoundary y y x = 2 * (y.current x : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [mixedBoundary, Solution.current, Complex.mul_re]
    ring
  · simp [mixedBoundary, Solution.current, Complex.mul_im]
    ring

/-- The phase derivative of the energy follows from Green's identity. Only continuity
of the Cauchy data and cell overlap is required. The phase set can be one-sided. -/
theorem hasDerivWithinAt_energy_eq_twice_current {V E : ℝ → ℝ} {T θ : ℝ} {s : Set ℝ}
    (y : (φ : ℝ) → Solution (fun x => V x - E φ))
    (hy : ∀ φ ∈ s, PhaseBoundary (y φ) T φ)
    (hθ : PhaseBoundary (y θ) T θ)
    (hu : ContinuousWithinAt (fun φ => (y φ).u 0) s θ)
    (hdu : ContinuousWithinAt (fun φ => (y φ).du 0) s θ)
    (hA : ContinuousWithinAt (fun φ => cellOverlap T (y θ) (y φ)) s θ)
    (hnorm : cellOverlap T (y θ) (y θ) = 1) :
    HasDerivWithinAt E (2 * (y θ).current 0) s θ := by
  let A := fun φ => cellOverlap T (y θ) (y φ)
  let B := fun φ => mixedBoundary (y θ) (y φ) 0
  let P := fun φ => conj (phaseMultiplier θ) * phaseMultiplier φ - 1
  have hP₀ : P θ = 0 := by simp [P, phase_conj_mul_self]
  have hPa : HasDerivAt P Complex.I θ := phase_difference_hasDerivAt θ
  have hB : ContinuousWithinAt B s θ :=
    ((continuousWithinAt_const.mul hdu).sub (continuousWithinAt_const.mul hu))
  have hA' : ContinuousWithinAt A s θ := hA
  have hA₀ : A θ = 1 := hnorm
  have hlimP := hasDerivWithinAt_iff_tendsto_slope.mp (hPa.hasDerivWithinAt (s := s))
  have hlimBA :
      Tendsto (fun φ => B φ / A φ) (𝓝[s \ {θ}] θ) (𝓝 (B θ / A θ)) :=
    (hB.tendsto.mono_left (nhdsWithin_mono _ diff_subset)).div
      (hA'.tendsto.mono_left (nhdsWithin_mono _ diff_subset)) (by simp [hA₀])
  have hlim := Complex.continuous_re.continuousAt.tendsto.comp (hlimP.neg.mul hlimBA)
  have hval : (-Complex.I * (B θ / A θ)).re = 2 * (y θ).current 0 := by
    rw [hA₀, div_one, show B θ = mixedBoundary (y θ) (y θ) 0 from rfl, mixedBoundary_self]
    simp [Complex.mul_re, Complex.mul_im]
  rw [Function.comp_def, hval] at hlim
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine hlim.congr' ?_
  have hnz : ∀ᶠ φ in 𝓝[s \ {θ}] θ, A φ ≠ 0 :=
    (hA'.tendsto.mono_left (nhdsWithin_mono _ diff_subset)).eventually_ne (by simp [hA₀])
  filter_upwards [self_mem_nhdsWithin, hnz] with φ hφ hφA
  have he := green_phase_identity (y θ) (y φ) hθ (hy φ hφ.1)
  change ((E φ - E θ : ℝ) : ℂ) * A φ = -(P φ) * B φ at he
  have hdiff : ((E φ - E θ : ℝ) : ℂ) = -(P φ) * (B φ / A φ) := by
    rw [← mul_div_assoc]
    exact (eq_div_iff hφA).mpr he
  change (-(slope P θ φ) * (B φ / A φ)).re = slope E θ φ
  rw [slope_def_module, slope_def_field, hP₀, sub_zero, Complex.real_smul]
  have hfactor : -((((φ - θ)⁻¹ : ℝ) : ℂ) * P φ) * (B φ / A φ) =
      (((φ - θ)⁻¹ : ℝ) : ℂ) * (-(P φ) * (B φ / A φ)) := by ring
  rw [hfactor, ← hdiff, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_comm _ _

/-- For unit cell mass the derivative equals twice the current at every spatial
point. At a closed phase endpoint this is a one-sided derivative. -/
theorem hasDerivWithinAt_normalized_energy {V E : ℝ → ℝ} {T θ : ℝ} {s : Set ℝ}
    (y : (φ : ℝ) → Solution (fun x => V x - E φ))
    (hy : ∀ φ ∈ s, PhaseBoundary (y φ) T φ) (hθ : θ ∈ s)
    (hu : ContinuousWithinAt (fun φ => (y φ).u 0) s θ)
    (hdu : ContinuousWithinAt (fun φ => (y φ).du 0) s θ)
    (hA : ContinuousWithinAt (fun φ => cellOverlap T (y θ) (y φ)) s θ)
    (hnorm : (∫ x in 0..T, ‖(y θ).u x‖ ^ 2) = 1) (x : ℝ) :
    HasDerivWithinAt E (2 * (y θ).current x) s θ := by
  rw [(y θ).current_conserved x 0]
  apply hasDerivWithinAt_energy_eq_twice_current y hy (hy θ hθ) hu hdu hA
  simp [cellOverlap_self, hnorm]

def cauchyPair {q : ℝ → ℝ} (y : Solution q) (x : ℝ) : ℂ × ℂ :=
  (y.u x, y.du x)

private def hillVectorField (V : ℝ → ℝ) (E : ℝ) (t : ℝ) (w : ℂ × ℂ) : ℂ × ℂ :=
  (w.2, ((V t - E : ℝ) : ℂ) * w.1)

private theorem hillVectorField_lipschitz {V : ℝ → ℝ} {E t : ℝ} {K : ℝ≥0}
    (hK : 1 ≤ K) (ht : ‖V t - E‖ ≤ K) : LipschitzWith K (hillVectorField V E t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  change max ‖x.2-y.2‖ ‖((V t-E : ℝ) : ℂ)*x.1-((V t-E : ℝ) : ℂ)*y.1‖ ≤
    (K : ℝ) * max ‖x.1-y.1‖ ‖x.2-y.2‖
  apply max_le
  · have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
    exact (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) hk)
  · rw [← mul_sub, norm_mul, Complex.norm_real]
    exact mul_le_mul ht (le_max_left _ _) (norm_nonneg _) K.coe_nonneg

private theorem cauchyPair_deriv {V : ℝ → ℝ} {E : ℝ}
    (y : Solution (fun x => V x - E)) (x : ℝ) :
    HasDerivAt (cauchyPair y) (hillVectorField V E x (cauchyPair y x)) x :=
  (y.hu x).prodMk (y.hdu x)

/-- Stability of the Cauchy state at nearby energies, uniformly over the cell. -/
private theorem cauchyPair_dist_le {V : ℝ → ℝ} {E F T M : ℝ} {K : ℝ≥0}
    (y : Solution (fun x => V x - E)) (z : Solution (fun x => V x - F))
    (hK : 1 ≤ K) (hV : ∀ t ∈ Icc 0 T, ‖V t - F‖ ≤ K) (hM : 0 ≤ M)
    (hy : ∀ t ∈ Icc 0 T, ‖y.u t‖ ≤ M) {x : ℝ} (hx : x ∈ Icc 0 T) :
    dist (cauchyPair z x) (cauchyPair y x) ≤
      gronwallBound (dist (cauchyPair z 0) (cauchyPair y 0)) K (|F-E| * M) T := by
  have hlip (t : ℝ) (ht : t ∈ Ico 0 T) :
      LipschitzOnWith K (hillVectorField V F t) univ :=
    (hillVectorField_lipschitz hK (hV t (Ico_subset_Icc_self ht))).lipschitzOnWith
  have herr (t : ℝ) (ht : t ∈ Ico 0 T) :
      dist (hillVectorField V E t (cauchyPair y t))
          (hillVectorField V F t (cauchyPair y t)) ≤ |F-E| * M := by
    rw [dist_eq_norm]
    change max ‖y.du t - y.du t‖ ‖((V t-E : ℝ) : ℂ)*y.u t-((V t-F : ℝ) : ℂ)*y.u t‖ ≤ _
    rw [sub_self, norm_zero, max_eq_right (norm_nonneg _), ← sub_mul, norm_mul,
      ← Complex.ofReal_sub, show V t - E - (V t - F) = F - E by ring, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hy t (Ico_subset_Icc_self ht)) (abs_nonneg _)
  have hb := dist_le_of_approx_trajectories_ODE_of_mem (εf := 0) hlip
    (HasDerivAt.continuousOn fun t _ => cauchyPair_deriv z t)
    (fun t _ => (cauchyPair_deriv z t).hasDerivWithinAt)
    (fun _ _ => by simp) (fun _ _ => trivial)
    (HasDerivAt.continuousOn fun t _ => cauchyPair_deriv y t)
    (fun t _ => (cauchyPair_deriv y t).hasDerivWithinAt)
    herr (fun _ _ => trivial) (δ := dist (cauchyPair z 0) (cauchyPair y 0)) le_rfl x hx
  rw [zero_add, sub_zero] at hb
  exact hb.trans (gronwallBound_mono dist_nonneg (mul_nonneg (abs_nonneg _) hM)
    K.coe_nonneg hx.2)

private theorem uniform_cauchy_state {V E : ℝ → ℝ} {T θ : ℝ} {s : Set ℝ}
    (hV : Continuous V)
    (y : (φ : ℝ) → Solution (fun x => V x - E φ))
    (hE : ContinuousWithinAt E s θ)
    (hdata : ContinuousWithinAt (fun φ => cauchyPair (y φ) 0) s θ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ φ in 𝓝[s] θ, ∀ x ∈ Icc 0 T, dist (cauchyPair (y φ) x) (cauchyPair (y θ) x) ≤ ε := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image
    hV.norm.continuousOn
  have hcont : Continuous (y θ).u :=
    continuous_iff_continuousAt.mpr (fun x => ((y θ).hu x).continuousAt)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image
    hcont.norm.continuousOn
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hy (x : ℝ) (hx : x ∈ Icc 0 T) : ‖(y θ).u x‖ ≤ M :=
    (hM₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  let K : ℝ≥0 := ⟨1 + max B 0 + ‖E θ‖, by positivity⟩
  have hKr : (1 : ℝ) ≤ K := by
    change (1 : ℝ) ≤ 1 + max B 0 + ‖E θ‖
    linarith [le_max_right B 0, norm_nonneg (E θ)]
  have hK : 1 ≤ K := by exact_mod_cast hKr
  have hK₀ : (K : ℝ) ≠ 0 := by linarith
  let d := fun φ => dist (cauchyPair (y φ) 0) (cauchyPair (y θ) 0)
  let err := fun φ => |E φ - E θ| * M
  let G := fun φ => gronwallBound (d φ) K (err φ) T
  have hd : ContinuousWithinAt d s θ := hdata.dist continuousWithinAt_const
  have herr : ContinuousWithinAt err s θ :=
    (continuous_abs.continuousAt.comp_continuousWithinAt (hE.sub continuousWithinAt_const)).mul
      continuousWithinAt_const
  have hG : ContinuousWithinAt G s θ := by
    have heq : G = fun φ => d φ * Real.exp ((K : ℝ)*T) +
        err φ / K * (Real.exp ((K : ℝ)*T) - 1) := by
      funext t
      exact congrFun (gronwallBound_of_K_ne_0 hK₀) T
    rw [heq]
    exact (hd.mul continuousWithinAt_const).add
      ((herr.div_const _).mul continuousWithinAt_const)
  have hG₀ : G θ = 0 := by simp [G, d, err, gronwallBound_ε0]
  have hEclose := Metric.tendsto_nhds.mp hE.tendsto 1 one_pos
  have hGclose := hG.tendsto.eventually_lt_const (show G θ < ε by rwa [hG₀])
  filter_upwards [hEclose, hGclose] with φ hφ hφG
  have hφ' : ‖E φ-E θ‖ < 1 := by simpa [dist_eq_norm] using hφ
  have hq (t : ℝ) (ht : t ∈ Icc 0 T) : ‖V t-E φ‖ ≤ K := by
    have hb : ‖V t‖ ≤ max B 0 := (hB ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    have he := norm_add_le (E φ-E θ) (E θ)
    rw [sub_add_cancel] at he
    have hn := norm_sub_le (V t) (E φ)
    change ‖V t - E φ‖ ≤ 1 + max B 0 + ‖E θ‖
    calc
      ‖V t - E φ‖ ≤ ‖V t‖ + ‖E φ‖ := hn
      _ ≤ max B 0 + (‖E φ-E θ‖ + ‖E θ‖) := add_le_add hb he
      _ ≤ _ := by linarith only [hφ'.le]
  exact fun x hx => (cauchyPair_dist_le (y θ) (y φ) hK hq hM hy hx).trans (le_of_lt hφG)

theorem overlap_continuousWithin {V E : ℝ → ℝ} {T θ : ℝ} {s : Set ℝ}
    (hT : 0 ≤ T) (hV : Continuous V)
    (y : (φ : ℝ) → Solution (fun x => V x - E φ))
    (hE : ContinuousWithinAt E s θ)
    (hdata : ContinuousWithinAt (fun φ => cauchyPair (y φ) 0) s θ) :
    ContinuousWithinAt (fun φ => cellOverlap T (y θ) (y φ)) s θ := by
  have hc (φ : ℝ) : Continuous (y φ).u :=
    continuous_iff_continuousAt.mpr (fun x => ((y φ).hu x).continuousAt)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image
    (hc θ).norm.continuousOn
  let M := 1 + max M₀ 0
  have hM : 0 < M := by dsimp [M]; positivity
  have hy (x : ℝ) (hx : x ∈ Icc 0 T) : ‖(y θ).u x‖ ≤ M :=
    (hM₀ ⟨x, hx, rfl⟩).trans (by dsimp [M]; linarith [le_max_left M₀ 0])
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := M * (T+1)
  have hC : 0 < C := by dsimp [C]; positivity
  let e := (ε/2)/C
  have he : 0 < e := div_pos (half_pos hε) hC
  filter_upwards [uniform_cauchy_state hV y hE hdata e he] with φ hφ
  let f (p x : ℝ) := conj ((y θ).u x) * (y p).u x
  have hf (p : ℝ) : Continuous (f p) := (Complex.continuous_conj.comp (hc θ)).mul (hc p)
  change dist (∫ x in 0..T, f φ x) (∫ x in 0..T, f θ x) < ε
  rw [dist_eq_norm, ← intervalIntegral.integral_sub ((hf φ).intervalIntegrable 0 T)
    ((hf θ).intervalIntegrable 0 T)]
  have hk := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => f φ x - f θ x) (a := 0) (b := T) (C := M*e) ?_
  · rw [sub_zero, abs_of_nonneg hT] at hk
    apply hk.trans_lt
    calc
      M*e*T ≤ e*C := by
        dsimp [C]
        nlinarith [mul_nonneg (mul_nonneg he.le hM.le) (show 0 ≤ (1 : ℝ) by norm_num)]
      _ = ε/2 := div_mul_cancel₀ _ hC.ne'
      _ < ε := by linarith
  · intro x hx
    rw [uIoc_of_le hT] at hx
    have hx' : x ∈ Icc 0 T := Ioc_subset_Icc_self hx
    have hb : ‖(y φ).u x - (y θ).u x‖ ≤ e := by
      have hd := hφ x hx'
      rw [dist_eq_norm] at hd
      change max ‖(y φ).u x-(y θ).u x‖ ‖(y φ).du x-(y θ).du x‖ ≤ e at hd
      exact (le_max_left _ _).trans hd
    dsimp [f]
    rw [← mul_sub, norm_mul, Complex.norm_conj]
    exact mul_le_mul (hy x hx') hb (norm_nonneg _) hM.le

/-- A continuous normalized branch needs only continuity of energy and Cauchy
data to satisfy the phase derivative formula. ODE stability supplies the overlap. -/
theorem hasDerivWithinAt_normalized_energy_of_cauchy_data {V E : ℝ → ℝ}
    {T θ : ℝ} {s : Set ℝ} (hT : 0 ≤ T) (hV : Continuous V)
    (y : (φ : ℝ) → Solution (fun x => V x - E φ))
    (hy : ∀ φ ∈ s, PhaseBoundary (y φ) T φ) (hθ : θ ∈ s)
    (hE : ContinuousWithinAt E s θ)
    (hu : ContinuousWithinAt (fun φ => (y φ).u 0) s θ)
    (hdu : ContinuousWithinAt (fun φ => (y φ).du 0) s θ)
    (hnorm : (∫ x in 0..T, ‖(y θ).u x‖ ^ 2) = 1) (x : ℝ) :
    HasDerivWithinAt E (2 * (y θ).current x) s θ :=
  hasDerivWithinAt_normalized_energy y hy hθ hu hdu
    (overlap_continuousWithin hT hV y hE (hu.prodMk hdu)) hnorm x

theorem cauchyPair_continuousWithin {V E : ℝ → ℝ} {T θ : ℝ} {s : Set ℝ}
    (hV : Continuous V) (y : (φ : ℝ) → Solution (fun x => V x - E φ))
    (hE : ContinuousWithinAt E s θ)
    (hdata : ContinuousWithinAt (fun φ => cauchyPair (y φ) 0) s θ)
    {x : ℝ} (hx : x ∈ Icc 0 T) :
    ContinuousWithinAt (fun φ => cauchyPair (y φ) x) s θ := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [uniform_cauchy_state (T := T) hV y hE hdata (ε/2) (half_pos he)]
    with φ hφ
  exact (hφ _ hx).trans_lt (half_lt_self he)

def phaseChart (M : Mat) (z : ℂ) : Vec :=
  ![(M 0 1 : ℂ), z - (M 0 0 : ℂ)]

theorem phaseChart_mulVec (M : Mat) (z : ℂ) (hz : IsMultiplier M z) :
    complexify M *ᵥ phaseChart M z = z • phaseChart M z := by
  have hchar := (multiplier_iff_characteristic M z).mp hz
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two] at hchar
  push_cast at hchar
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, complexify, phaseChart]
  · ring
  · linear_combination -hchar

theorem phaseChart_ne_zero (M : Mat) {z : ℂ} (hz : z.im ≠ 0) : phaseChart M z ≠ 0 := by
  intro he
  apply hz
  have h := congrArg (fun a : Vec => (a 1).im) he
  simpa [phaseChart, Complex.sub_im] using h

theorem phaseBoundary_iff_state {q : ℝ → ℝ} (y : Solution q) (T θ : ℝ) :
    PhaseBoundary y T θ ↔ y.state T = phaseMultiplier θ • y.state 0 := by
  constructor
  · rintro ⟨hu, hdu⟩
    ext i
    fin_cases i <;> simp [Solution.state, hu, hdu]
  · intro h
    constructor
    · simpa [Solution.state] using congrArg (fun v : Vec => v 0) h
    · simpa [Solution.state] using congrArg (fun v : Vec => v 1) h

/-- The nonreal multiplier has a continuous Cauchy-data chart along any continuous
energy branch satisfying the fixed-phase discriminant equation. -/
theorem exists_continuous_cauchy_branch {V E : ℝ → ℝ} {T θ : ℝ} {s : Set ℝ}
    (hV : Continuous V) (hT : 0 < T) (hp : Function.Periodic V T)
    (hE : ContinuousWithinAt E s θ)
    (hΔ : ∀ φ ∈ s, discriminant (hV.sub (continuous_const (y := E φ))) hT
      (fun x => congrArg (fun r => r - E φ) (hp x)) = 2 * Real.cos φ)
    (hz : (phaseMultiplier θ).im ≠ 0) :
    ∃ y : (φ : ℝ) → Solution (fun x => V x - E φ),
      (∀ φ ∈ s, PhaseBoundary (y φ) T φ) ∧ (y θ).state 0 ≠ 0 ∧
      ContinuousWithinAt (fun φ => (y φ).u 0) s θ ∧
      ContinuousWithinAt (fun φ => (y φ).du 0) s θ := by
  let hcont (φ : ℝ) : Continuous (fun x => V x - E φ) := hV.sub continuous_const
  let hper (φ : ℝ) : Function.Periodic (fun x => V x - E φ) T :=
    fun x => congrArg (fun r => r - E φ) (hp x)
  let S (φ : ℝ) : BasisPair (fun x => V x - E φ) :=
    (exists_normalized_pair (hcont φ) hT (hper φ)).choose
  have hS (φ : ℝ) : (S φ).state 0 = 1 :=
    (exists_normalized_pair (hcont φ) hT (hper φ)).choose_spec
  have hdata (w : Vec) (φ : ℝ) : (fromData (S φ) w).state 0 = w := by
    simp [fromData_state, hS]
  have hcu (w : Vec) : ContinuousWithinAt (fun φ => (fromData (S φ) w).u T) s θ := by
    have h₀ : (fun φ => cauchyPair (fromData (S φ) w) 0) = fun _ => (w 0, w 1) := by
      funext φ
      apply Prod.ext
      · simpa [cauchyPair, Solution.state] using congrArg (fun v : Vec => v 0) (hdata w φ)
      · simpa [cauchyPair, Solution.state] using congrArg (fun v : Vec => v 1) (hdata w φ)
    exact (cauchyPair_continuousWithin hV (fun φ => fromData (S φ) w) hE
      (h₀ ▸ continuousWithinAt_const) (show T ∈ Icc 0 T from ⟨hT.le, le_rfl⟩)).fst
  have hu : ContinuousWithinAt (fun φ => ((S φ).u T : ℂ)) s θ := by
    simpa [fromData] using hcu ![1, 0]
  have hv : ContinuousWithinAt (fun φ => ((S φ).v T : ℂ)) s θ := by
    simpa [fromData] using hcu ![0, 1]
  let w := fun φ => phaseChart ((S φ).state T) (phaseMultiplier φ)
  let y := fun φ => fromData (S φ) (w φ)
  have hi (φ : ℝ) : (y φ).state 0 = w φ := hdata _ _
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro φ hφ
    apply (phaseBoundary_iff_state _ _ _).mpr
    rw [hi, show (y φ).state T = complexify ((S φ).state T) *ᵥ w φ from fromData_state _ _ _]
    apply phaseChart_mulVec
    have h := hΔ φ hφ
    rw [discriminant_eq_trace (hcont φ) hT (hper φ) (S φ) (hS φ)] at h
    exact (multiplier_iff_bloch_solution (S φ) (hS φ) T (hper φ) _).mpr
      ((fixed_phase_criterion (S φ) (hS φ) T (hper φ) φ).mp h)
  · rw [hi]
    exact phaseChart_ne_zero _ hz
  · have he : (fun φ => (y φ).u 0) = fun φ => ((S φ).v T : ℂ) := by
      funext φ
      simpa [w, phaseChart, Solution.state, Maxwell.Grating.SolutionPair.state] using
        congrArg (fun v : Vec => v 0) (hi φ)
    rwa [he]
  · have he : (fun φ => (y φ).du 0) = fun φ => phaseMultiplier φ - ((S φ).u T : ℂ) := by
      funext φ
      simpa [w, phaseChart, Solution.state, Maxwell.Grating.SolutionPair.state] using
        congrArg (fun v : Vec => v 1) (hi φ)
    rw [he]
    exact ((show Continuous phaseMultiplier by unfold phaseMultiplier; fun_prop).continuousWithinAt).sub hu

theorem cellMass_pos {q : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (y : Solution q) (hy : y.state 0 ≠ 0) :
    0 < ∫ x in 0..T, ‖y.u x‖ ^ 2 := by
  have hc : Continuous y.u := continuous_iff_continuousAt.mpr (fun x => (y.hu x).continuousAt)
  apply intervalIntegral.integral_pos hT (hc.norm.pow 2).continuousOn
    (fun x _ => sq_nonneg _)
  by_contra! h
  have hzero (x : ℝ) (hx : x ∈ Icc 0 T) : y.u x = 0 :=
    norm_eq_zero.mp (by nlinarith [h x hx, norm_nonneg (y.u x)])
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hd : HasDerivWithinAt (fun _ : ℝ => (0 : ℂ)) (y.du 0) (Icc 0 T) 0 :=
    (y.hu 0).hasDerivWithinAt.congr_of_mem (fun x hx => (hzero x hx).symm) h0
  have hd0 : y.du 0 = 0 := by
    simpa using (hd.derivWithin (uniqueDiffOn_Icc hT 0 h0)).symm
  apply hy
  ext i
  fin_cases i <;> simp [Solution.state, hzero 0 h0, hd0]

private def scaledSolution {q : ℝ → ℝ} (c : ℂ) (y : Solution q) : Solution q where
  u x := c * y.u x
  du x := c * y.du x
  hu x := (y.hu x).const_mul c
  hdu x := by
    convert (y.hdu x).const_mul c using 1
    ring

/-- A continuous energy branch satisfying the Hill discriminant equation has
the normalized current as its phase derivative at every nonreal multiplier. -/
theorem exists_normalized_phase_derivative {V E : ℝ → ℝ} {T θ : ℝ} {s : Set ℝ}
    (hV : Continuous V) (hT : 0 < T) (hp : Function.Periodic V T)
    (hθ : θ ∈ s) (hE : ContinuousWithinAt E s θ)
    (hΔ : ∀ φ ∈ s, discriminant (hV.sub (continuous_const (y := E φ))) hT
      (fun x => congrArg (fun r => r - E φ) (hp x)) = 2 * Real.cos φ)
    (hz : (phaseMultiplier θ).im ≠ 0) :
    ∃ y : Solution (fun x => V x - E θ), PhaseBoundary y T θ ∧
      (∫ x in 0..T, ‖y.u x‖ ^ 2) = 1 ∧
      ∀ x : ℝ, HasDerivWithinAt E (2 * y.current x) s θ := by
  obtain ⟨y, hy, hy₀, hu, hdu⟩ :=
    exists_continuous_cauchy_branch hV hT hp hE hΔ hz
  let m := ∫ x in 0..T, ‖(y θ).u x‖ ^ 2
  have hm : 0 < m := cellMass_pos hT (y θ) hy₀
  let a := (Real.sqrt m)⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hm)
  have ha₂ : a ^ 2 * m = 1 := by
    dsimp [a]
    rw [inv_pow, Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne']
  let z := fun φ => scaledSolution (a : ℂ) (y φ)
  have hz' (φ : ℝ) (hφ : φ ∈ s) : PhaseBoundary (z φ) T φ := by
    obtain ⟨h₁, h₂⟩ := hy φ hφ
    unfold PhaseBoundary
    exact ⟨by simp only [z, scaledSolution, h₁]; ring,
      by simp only [z, scaledSolution, h₂]; ring⟩
  have hzN : (∫ x in 0..T, ‖(z θ).u x‖ ^ 2) = 1 := by
    simp only [z, scaledSolution, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha, mul_pow, intervalIntegral.integral_const_mul]
    exact ha₂
  refine ⟨z θ, hz' θ hθ, hzN, fun x => ?_⟩
  exact hasDerivWithinAt_normalized_energy_of_cauchy_data hT.le hV z hz' hθ hE
    (continuousWithinAt_const.mul hu) (continuousWithinAt_const.mul hdu) hzN x

end Maxwell.Hill
