import Maxwell.GratingConcatenation
import Maxwell.PointwiseGratingLibrary
import Maxwell.HillSlab
import Maxwell.HillStateBound

/-! # Physical gratings suppress normalized Hill current -/

noncomputable section
namespace Maxwell.Hill

open Maxwell.Grating Set MeasureTheory
open scoped ContDiff

private theorem native_slab_endpoints {k : ℕ} {T : ℝ} (hT : 0 < T) (m : Fin k → ℕ)
    (hm : ∀ i, 0 < m i) (n : ℕ) (i : Fin k) :
    0 ≤ concatenationStart T m n i ∧
      concatenationStart T m n i + (n : ℝ) * ((m i : ℝ) * T) ≤ concatenationPeriod T m n := by
  let Q := concatenationCommonPeriod T m
  have hQ : 0 < Q := concatenationCommonPeriod_pos hT m hm
  obtain ⟨d, hd, hQi⟩ := concatenationCommonPeriod_nat_mul hT m hm i
  have hTi : 0 < (m i : ℝ) * T := mul_pos (by exact_mod_cast hm i) hT
  have hcomp : (m i : ℝ) * T ≤ Q := by
    change (m i : ℝ) * T ≤ concatenationCommonPeriod T m
    rw [hQi]
    exact le_mul_of_one_le_left hTi.le (by exact_mod_cast hd)
  have hi : (i.val : ℝ) + 1 ≤ (k : ℝ) + 1 := by
    have h : (i.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast i.isLt.le
    linarith
  have hib := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi
    (by positivity : 0 ≤ (n : ℝ) + 4)) hQ.le
  have hlen := mul_le_mul_of_nonneg_left hcomp (Nat.cast_nonneg (α := ℝ) n)
  constructor
  · change 0 ≤ ((i.val : ℝ) * ((n : ℝ) + 4) + 2) * Q
    positivity
  · change ((i.val : ℝ) * ((n : ℝ) + 4) + 2) * Q + (n : ℝ) * ((m i : ℝ) * T) ≤
      ((k : ℝ) + 1) * ((n : ℝ) + 4) * Q
    nlinarith only [hib, hlen, hQ]

set_option maxHeartbeats 1000000 in
/-- At every parameter in a compact set with nonzero coupling, a single nearby
smooth grating suppresses the current of every normalized Bloch solution.
Its period grows linearly in the native repeat count, and the current bound
decays exponentially with constants independent of the repeat count. -/
theorem exists_current_suppressed_grating {T ε C R M : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (W : ℝ → ℝ) (hW : ContDiff ℝ ∞ W) (hpW : Function.Periodic W T)
    (hM : ∀ x, |W x| ≤ M) {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hnonzero : ∀ p ∈ S, p.1 ≠ 0) (hC : ∀ p ∈ S, |p.1| ≤ C) (hR : ∀ p ∈ S, |p.2| ≤ R) :
    ∃ L η H : ℝ, 0 < L ∧ 0 < η ∧ 0 < H ∧
      (∃ D : ℕ, 0 < D ∧ L = (D : ℝ) * T) ∧
      ∀ n : ℕ, 1 ≤ L * ((n : ℝ) + 4) →
        ∃ U : ℝ → ℝ, ContDiff ℝ ∞ U ∧ Function.Periodic U (L * ((n : ℝ) + 4)) ∧
          (∀ x, |U x - W x| ≤ ε / 2) ∧
          ∀ p ∈ S, ∀ θ : ℝ, ∀ y : Solution (fun x => p.1 * U x - p.2),
            PhaseBoundary y (L * ((n : ℝ) + 4)) θ →
            (∫ x in 0..(L * ((n : ℝ) + 4)), ‖y.u x‖ ^ 2) = 1 →
            ∀ x, |y.current x| ≤ H * Real.exp (-((n : ℝ) * Real.arcosh (1 + η / 2))) := by
  classical
  obtain ⟨F, η, hη, hlib⟩ := exists_finite_close_hyperbolic_library hT hε W hW hpW hS hnonzero
  let k := F.card
  let e : Fin k ≃ ↥F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let V (i : Fin k) := (e i).val.potential
  let m (i : Fin k) := (e i).val.cellCount
  have hm (i : Fin k) : 0 < m i := (e i).val.cellCount_pos
  have hV (i : Fin k) : ContDiff ℝ ∞ (V i) := (e i).val.smooth
  have hpV (i : Fin k) : Function.Periodic (V i) ((m i : ℝ) * T) := (e i).val.periodic
  have hclose (i : Fin k) (x : ℝ) : |V i x - W x| ≤ ε / 2 := (e i).val.close x
  let Q := concatenationCommonPeriod T m
  let L := ((k : ℝ) + 1) * Q
  let K := C * (M + ε / 2) + R
  let H := 1 + (stateNormConstant * (K + 2)) ^ 2
  let D : ℕ := (k + 1) * ∏ i, m i
  have hQ : 0 < Q := concatenationCommonPeriod_pos hT m hm
  have hL : 0 < L := by dsimp [L]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hD : 0 < D := Nat.mul_pos (Nat.succ_pos k) (Finset.prod_pos fun i _ => hm i)
  have hDL : L = (D : ℝ) * T := by
    simp [L, Q, concatenationCommonPeriod, D, mul_assoc]
  refine ⟨L, η, H, hL, hη, hH, ⟨D, hD, hDL⟩, ?_⟩
  intro n hlarge
  let P := L * ((n : ℝ) + 4)
  have hP : concatenationPeriod T m n = P := by
    unfold concatenationPeriod P L Q
    ring
  obtain ⟨U, hU, hpU, hUW, hslabs⟩ :=
    exists_smooth_periodic_concatenation hT (half_pos hε).le W hW hpW V m hm hV hpV hclose n
  have hpU' : Function.Periodic U P := hP ▸ hpU
  refine ⟨U, hU, hpU', hUW, ?_⟩
  intro p hp θ y hy hmass x
  obtain ⟨profile, hj, htr⟩ := hlib p hp
  let i := e.symm ⟨profile, hj⟩
  have hei : e i = ⟨profile, hj⟩ := e.apply_symm_apply _
  let Ti := (m i : ℝ) * T
  let a := concatenationStart T m n i
  have hTi : 0 < Ti := mul_pos (by exact_mod_cast hm i) hT
  obtain ⟨d, hd, hQi⟩ := concatenationCommonPeriod_nat_mul hT m hm i
  have hTiQ : Ti ≤ Q := by
    change Ti ≤ concatenationCommonPeriod T m
    rw [hQi]
    exact le_mul_of_one_le_left hTi.le (by exact_mod_cast hd)
  have hmatches (z : ℝ) (hz : z ∈ Icc 0 ((n : ℝ) * Ti)) :
      p.1 * U (a + z) - p.2 = p.1 * V i z - p.2 := by
    rw [hslabs i z ⟨hz.1, hz.2.trans (mul_le_mul_of_nonneg_left hTiQ (Nat.cast_nonneg _))⟩]
  have hends : ({a, a + (n : ℝ) * Ti} : Set ℝ) ⊆ Icc 0 P := by
    obtain ⟨hla, hua⟩ := native_slab_endpoints hT m hm n i
    rw [hP] at hua
    have hla' : 0 ≤ a := hla
    have hua' : a + (n : ℝ) * Ti ≤ P := hua
    have hlen : 0 ≤ (n : ℝ) * Ti := mul_nonneg (Nat.cast_nonneg _) hTi.le
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨hla', (le_add_of_nonneg_right hlen).trans hua'⟩
    · exact ⟨add_nonneg hla' hlen, hua'⟩
  let q (z : ℝ) := p.1 * V i z - p.2
  have hq : Continuous q := (continuous_const.mul (hV i).continuous).sub continuous_const
  have hpq : Function.Periodic q Ti := by
    intro z
    change p.1 * V i (z + Ti) - p.2 = p.1 * V i z - p.2
    rw [hpV i z]
  obtain ⟨s, hs⟩ := exists_normalized_pair hq hTi hpq
  have htrace : 2 + η ≤ |(s.state Ti).trace| := by
    rw [← couplingDiscriminant_eq_trace_of_basisPair (V i) (hV i).continuous hTi (hpV i) p s hs]
    simpa only [V, m, Ti, hei] using htr
  have hpot (z : ℝ) : |p.1 * U z - p.2| ≤ K := by
    have hUb : |U z| ≤ M + ε / 2 := by
      calc
        |U z| = |U z - W z + W z| := by rw [sub_add_cancel]
        _ ≤ |U z - W z| + |W z| := abs_add_le _ _
        _ ≤ _ := by linarith [hUW z, hM z]
    unfold K
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    exact add_le_add (mul_le_mul (hC p hp) hUb (abs_nonneg _) ((abs_nonneg _).trans (hC p hp)))
      (hR p hp)
  have hstate (z : ℝ) (hz : z ∈ Icc 0 P) :
      ‖y.u z‖ ≤ K + 2 ∧ ‖y.du z‖ ≤ K + 2 :=
    normalized_state_bound ((continuous_const.mul hU.continuous).sub continuous_const)
      hlarge (fun z _ => hpot z) y hy hmass hz
  have hg : 0 ≤ 2 * η := by positivity
  have htr' : 2 + (2 * η) / 2 ≤ |(s.state Ti).trace| := by linarith only [htrace]
  have hcur := current_le_of_matching_slab (a := a) hTi n hmatches hpq s hs y hg htr'
    (fun z hz => (hstate z (hends hz)).1) (fun z hz => (hstate z (hends hz)).2) x
  have harg : 1 + (2 * η) / 4 = 1 + η / 2 := by ring
  rw [harg] at hcur
  exact hcur.trans (mul_le_mul_of_nonneg_right (by dsimp [H]; linarith) (Real.exp_nonneg _))

end Maxwell.Hill
