import MaxwellND.Gratings
import MaxwellND.IntervalCover
import MaxwellND.PoleCover
import MaxwellND.RegularAdmission
import MaxwellND.Chambers
import MaxwellND.SeedBudgets

/-! A smooth scalar axial profile whose exact Hill admission set misses a closed interval. -/

noncomputable section

namespace MaxwellND

open Set Maxwell Hill
open scoped BigOperators BoundedContinuousFunction ContDiff

/-- Exact scalar Hill admission at squared energy `z` for either a regular
reciprocal relation or a degenerate pole relation. The phase parameters may be
arbitrary real numbers, so this includes any choice of Brillouin zone. -/
def HillAdmitted (D P : ℕ) (hP : 0 < P) (W : ℝ →ᵇ ℝ)
    (hW : Function.Periodic W (P : ℝ)) (z : ℝ) : Prop :=
  ∃ (t : ℝ) (k μ : Fin (D+1) → ℝ), t ∈ Icc 0 (D : ℝ) ∧
    (∑ i, μ i) = z ∧ PoleRelation (@axisValue D) μ t ∧
    ∀ i, couplingDiscriminant W W.continuous (by exact_mod_cast hP) hW
      (-(t - axisValue i) * z, μ i) = 2 * Real.cos ((P : ℝ) * k i)

/-- For every dimension of at least three, two nested smooth gratings exclude
the actual scalar Hill admission data from a positive-width closed interval
strictly inside the squared-energy window `[1,2]`. -/
theorem exists_hill_seed_small (D : ℕ) (hD : 2 ≤ D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P : ℕ) (hP : 0 < P) (W : ℝ →ᵇ ℝ)
      (hW : Function.Periodic W (P : ℝ)) (a b : ℝ),
      ContDiff ℝ ∞ (W : ℝ → ℝ) ∧
      (∀ x, |W x| ≤ δ) ∧
      1 < a ∧ a < b ∧ b < 2 ∧
      ∀ z ∈ Icc a b, ¬ HillAdmitted D P hP W hW z := by
  classical
  let v : ℝ := min δ (1 / (1000*((D:ℝ)+1)^3))
  have hv : 0 < v := lt_min hδ (by positivity)
  have hD' : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  obtain ⟨g, hg, h, hdiv, hclose, hw⟩ := exists_grating_pair D hv
    (fun P => seedRegularBudget D P v) (fun P => seedRegularBudget_pos hD P hv.le)
  let τ := poleTolerance D g.P
  let K := seedRegularFactor D v τ
  have num := seed_numeric_bounds hD hv.le (show v ≤ 1 / (1000*((D:ℝ)+1)^3) from min_le_right _ _)
    (ζ := τ) (w₁ := g.width) (w₂ := h.width) (Q := h.P) (P := g.P)
    le_rfl hg.le hw
  have hvg (x : ℝ) : |g.V x| ≤ v := (g.small x).trans (by linarith)
  have hvh (x : ℝ) : |h.V x| ≤ v := (h.small x).trans (by linarith)
  have hclose' (x : ℝ) : |h.V x - g.V x| ≤ τ := (hclose x).trans (min_le_right _ _)
  obtain ⟨N, hN⟩ := hdiv
  have hNpos : 0 < N := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hN; exact h.hP.ne' hN)
  have hPT : (h.P : ℝ) = (N : ℝ)*(g.P : ℝ) := by exact_mod_cast hN.trans (Nat.mul_comm _ _)
  letI : Fact (0 < (g.P : ℝ)) := ⟨by exact_mod_cast g.hP⟩
  letI : Fact (0 < (h.P : ℝ)) := ⟨by exact_mod_cast h.hP⟩
  have haxis (m i : Fin (D+1)) : |axisValue m-axisValue i| ≤ (D:ℝ) :=
    axisValue_distance (axisValue_bounds m) i
  obtain ⟨pl, pr, hpord, hplen, hpcover⟩ :=
    pole_cover_of_hill_admission g.hP (show (0:ℝ) < h.P from Fact.out) hNpos hPT
      g.V h.V g.period h.period (@axisValue D) haxis axisValue_separation
      hvg hvh hclose' g.width_pos.le g.bands num.tau_pos.le num.tau_small
      num.pole_small (by simpa using num.pole_sum) num.pole_margin num.pole_lip num.pole_error
  have hPoleLen : (∑ q, (pr q-pl q)) < 1/16 := by
    refine hplen.trans_lt ?_
    push_cast
    exact num.pole_total
  let Reg := Fin D × (Fin (D+1) → Fin (h.P+3))
  let refs (q : Reg) := hillRegularReference (@axisValue D) h.V h.period
    (fun i => (q.2 i : ℕ)) 0
  let points (q : Reg) := regularPoints (@axisValue D) (chamber D q.1 τ) h.width (refs q)
  let energies (q : Reg) : Set ℝ := Prod.snd '' points q
  have hRegDiam (q : Reg) {x y : ℝ} (hx : x ∈ energies q) (hy : y ∈ energies q) :
      |x-y| ≤ K*h.width := by
    obtain ⟨r, hr, rfl⟩ := hx
    obtain ⟨r', hr', rfl⟩ := hy
    obtain ⟨ha, hlo, hhi, hsign⟩ := chamber_bounds q.1 num.tau_pos
    have hh := hillRegularReference_energy_span (hp := h.period)
      (j := fun i => (q.2 i : ℕ)) (k := 0)
      hvh num.tau_pos hD' ha hlo hhi hsign
      (by simpa using num.reg_width_sum) (by simpa using num.reg_contrast) hr hr'
    simpa [K, seedRegularFactor] using hh
  have hK : 0 < K := seedRegularFactor_pos D g.P hv.le
  choose rl rr hrord hrlen hrcover using fun q : Reg => compact_interval_for_band
    (s := energies q) (mul_nonneg hK.le h.width_pos.le)
    (fun _ hx _ hy => hRegDiam q hx hy)
  have hRegLen : (∑ q, (rr q-rl q)) < 1/16 := by
    calc
      _ ≤ ∑ _q : Reg, K*h.width := Finset.sum_le_sum fun q _ => hrlen q
      _ = (D:ℝ)*((h.P:ℝ)+3)^(D+1)*(K*h.width) := by
        simp [Reg, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
      _ < _ := num.reg_total
  let c : Cover.Family (Sum (PoleLabel D g.P) Reg) :=
    ⟨Sum.elim pl rl, Sum.elim pr rr, fun q => by cases q <;> first | apply hpord | apply hrord⟩
  let target : Set ℝ := {z | HillAdmitted D h.P h.hP h.V h.period z}
  have hcover : target ∩ Icc 1 2 ⊆ c.carrier := by
    rintro z ⟨⟨t,k,μ,ht,hsum,hrel,hdisc⟩,hz⟩
    rcases pole_or_chamber num.tau_pos ht with ⟨m, hm⟩ | ⟨j, hj⟩
    · have hroot (i : Fin (D+1)) :
          |energyDiscriminant
            ((-(t - axisValue i) * z) • h.V : ℝ →ᵇ ℝ).continuous
            (show (0:ℝ) < h.P from Fact.out)
            (scaledPotential_periodic h.V h.period (-(t - axisValue i) * z)) (μ i)| ≤ 2 := by
        change |couplingDiscriminant h.V h.V.continuous
          (show (0:ℝ) < h.P from Fact.out) h.period (-(t-axisValue i)*z, μ i)| ≤ 2
        rw [hdisc i, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ((h.P:ℝ)*k i))
          (by norm_num : (0:ℝ) ≤ 2)
      obtain ⟨q, _, hq⟩ := hpcover m μ z t hz (axisValue_distance ht) hm hsum hrel hroot
      exact mem_iUnion.mpr ⟨Sum.inl q, hq⟩
    · obtain ⟨_, hlo, hhi, _⟩ := chamber_bounds j num.tau_pos
      have hsec : ∑ i, μ i / regularDenom (@axisValue D) i t = 0 := by
        rcases hrel with hreg | ⟨i, hi, _⟩
        · exact hreg.2
        · have hcontra := hlo t hj i
          have hzero : τ ≤ 0 := by simpa only [hi, sub_self, abs_zero] using hcontra
          exact False.elim ((not_le_of_gt num.tau_pos) hzero)
      obtain ⟨kidx, hkidx⟩ := regularPoints_admits_of_grating h.hP h.V h.period
        hvh hD'.le num.reg_index (by simpa using num.reg_sum)
        (show τ ≤ τ from le_rfl) num.reg_width h.bands hj hz (hlo t hj) (hhi t hj) k μ hdisc hsum hsec
      exact mem_iUnion.mpr ⟨Sum.inr (j, kidx), hrcover (j,kidx) ⟨(t,z), hkidx, rfl⟩⟩
  have hlen : c.totalLength < 1/8 := by
    unfold Cover.Family.totalLength
    rw [Fintype.sum_sum_type]
    change (∑ q, (pr q-pl q)) + (∑ q, (rr q-rl q)) < _
    linarith only [hPoleLen, hRegLen]
  let M : ℝ := Fintype.card (Sum (PoleLabel D g.P) Reg)
  let r : ℝ := 1/(4*(M+1))
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hr : 0 < r := by dsimp [r]; positivity
  have hradius : 2*(M+1)*r = 1/2 := by
    have hm : M + 1 ≠ 0 := by positivity
    dsimp [r]
    field_simp
    norm_num
  obtain ⟨x, hleft, hright, hx⟩ := Cover.exists_closed_gap c hr
    (show c.totalLength + 2*(M+1)*r < (2:ℝ)-1 by rw [hradius]; linarith) hcover
  exact ⟨h.P, h.hP, h.V, h.period, x-r, x+r, h.smooth, (fun x => (hvh x).trans (min_le_left _ _)),
    hleft, by linarith, hright, fun z hz ha => (disjoint_left.mp hx) hz ha⟩

theorem exists_hill_seed (D : ℕ) (hD : 2 ≤ D) :
    ∃ (P : ℕ) (hP : 0 < P) (W : ℝ →ᵇ ℝ)
      (hW : Function.Periodic W (P : ℝ)) (a b : ℝ),
      ContDiff ℝ ∞ (W : ℝ → ℝ) ∧
      (∀ x, |W x| ≤ 1 / (1000 * ((D : ℝ)+1)^3)) ∧
      1 < a ∧ a < b ∧ b < 2 ∧
      ∀ z ∈ Icc a b, ¬ HillAdmitted D P hP W hW z :=
  exists_hill_seed_small D hD (by positivity)

end MaxwellND

#print axioms MaxwellND.exists_hill_seed
