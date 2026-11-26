import MaxwellND.CellInsertion
import MaxwellND.PeriodicComparison
import MaxwellND.Collar

/-! A retained magnetic norm and a symmetric first-order residual suffice
for quantitative comparison to the periodic frequencies of the same medium. -/
noncomputable section
namespace MaxwellND
open Filter MeasureTheory Set
open scoped BoundedContinuousFunction InnerProductSpace
local instance stripQuasimodeCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
variable {n : ℕ}

/-- Both fields of an exact first-order eigenpair can be normalized together
with a strictly positive lower bound for the magnetic norm, uniformly in frequency. -/
theorem Cell.frequencyPair_magnetic_lower_bound {k : Symbol.Wavevector n}
    {A : Cell.Electric n →L[ℂ] Cell.Electric n} {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (hco : ∀ E, m * ‖E‖^2 ≤ (inner ℂ (A E) E).re)
    {B : Cell.Magnetic n} {E : Cell.Electric n} (halt : ∀ q, Cell.Alternating (B q))
    (h : Cell.FrequencyPair k A ω B E) (hnorm : ‖B‖+‖E‖=1) :
    Real.sqrt (2*m) / (1+Real.sqrt (2*m)) ≤ ‖B‖ := by
  have hg := Cell.green halt h.1 h.2
  rw [inner_smul_right, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K] at hg
  have hr := congrArg Complex.re hg
  have he : ω * ‖B‖^2 = 2 * (ω * (inner ℂ (A E) E).re) := by
    simpa [← Complex.ofReal_pow, Complex.mul_re] using hr
  have eq : ‖B‖^2 = 2*(inner ℂ (A E) E).re := by
    apply mul_left_cancel₀ hω.ne'
    linarith [he]
  have hsq : (Real.sqrt (2*m)*‖E‖)^2 ≤ ‖B‖^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), eq]
    nlinarith [hco E]
  have hle := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp hsq
  apply (div_le_iff₀ (show 0 < 1+Real.sqrt (2*m) by positivity)).2
  nlinarith [congrArg (fun x : ℝ => Real.sqrt (2*m)*x) hnorm]

/-- A positive squared-frequency eigenpair gives a normalized pair in the
symmetric first-order convention, with uniform magnetic mass. -/
theorem Cell.normalizedFrequencyPair_of_pair {k : Symbol.Wavevector n}
    {A : Cell.Electric n →L[ℂ] Cell.Electric n} {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (hco : ∀ E, m*‖E‖^2 ≤ (inner ℂ (A E) E).re)
    {B : Cell.Magnetic n} {E : Cell.Electric n} (hB : B ≠ 0) (h : Cell.Pair k A (ω^2) B E) :
    ∃ H : Cell.Magnetic n, ∃ G : Cell.Electric n, Cell.FrequencyPair k A ω H G ∧
      (∀ q, Cell.Alternating (H q)) ∧ ‖H‖+‖G‖=1 ∧
      Real.sqrt (2*m)/(1+Real.sqrt (2*m)) ≤ ‖H‖ := by
  let H : Cell.Magnetic n := (ω:ℂ) • B
  have hω' : (ω:ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hH : H ≠ 0 := smul_ne_zero hω' hB
  have hp : Cell.FrequencyPair k A ω H E := by
    constructor
    · intro q
      rw [h.2 q]
      change ((ω^2:ℝ):ℂ) • B q = (ω:ℂ) • (ω:ℂ) • B q
      rw [smul_smul, Complex.ofReal_pow, pow_two]
    · intro q
      change Cell.codifferentialMode _ ((ω:ℂ) • B q) = (ω:ℂ) • (A E) q
      rw [map_smul, h.1 q]
  let T := ‖H‖+‖E‖
  have hT : 0 < T := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hH) (norm_nonneg _)
  let c : ℂ := (T⁻¹:ℝ)
  have hc : ‖c‖ = T⁻¹ := by
    exact (Complex.norm_real _).trans ((Real.norm_eq_abs _).trans (abs_of_pos (inv_pos.mpr hT)))
  have hpn : Cell.FrequencyPair k A ω (c • H) (c • E) := by
    constructor
    · intro q
      change Cell.exteriorMode _ (c • E q) = (ω:ℂ) • c • H q
      rw [map_smul, hp.1 q]
      exact smul_comm c (ω:ℂ) (H q)
    · intro q
      change Cell.codifferentialMode _ (c • H q) = (ω:ℂ) • (A (c • E)) q
      rw [map_smul, map_smul, hp.2 q]
      exact smul_comm c (ω:ℂ) ((A E) q)
  have hn : ‖c • H‖+‖c • E‖=1 := by
    simp only [norm_smul,hc,← mul_add]
    exact inv_mul_cancel₀ hT.ne'
  have halt (q : Cell.Lattice n) : Cell.Alternating ((c • H) q) := by
    have hAlt := ((Cell.pair_closed (pow_ne_zero 2 hω.ne') h) q).choose
    intro i j
    change c * ((ω:ℂ)* B q (j,i)) = -(c * ((ω:ℂ)* B q (i,j)))
    rw [hAlt i j, mul_neg, mul_neg]
  exact ⟨_,_,hpn,halt,hn,Cell.frequencyPair_magnetic_lower_bound hm hω hco halt hpn hn⟩

/-- A periodic quasimode for every true Bloch frequency of the strip.
The perturbation and high-frequency window are fixed before choosing N. -/
def StripPeriodicQuasimodes (n : ℕ) : Prop :=
  ∀ b : Space n →ᵇ ℝ, ∀ hb : SmoothCollar b, ∀ t : ℝ, 0 < t →
    ∃ (s : StripFamily b t) (N₀ : ℕ) (a B β D : ℝ), 0 < a ∧ a < B ∧ 0 < β ∧ 0 ≤ D ∧
      ∀ N, N₀ ≤ N → ∀ ω ∈ s.frequencies hb N, ω ∈ Icc (a*N) (B*N) →
        ∃ (H F : Cell.Magnetic n) (E G : Cell.Electric n), (∀ q, Cell.Alternating (H q)) ∧
          Cell.Exterior 0 E F ∧ Cell.Codifferential 0 H G ∧ β ≤ ‖H‖ ∧
          ‖F - (ω:ℂ) • H‖ + ‖G - (ω:ℂ) • s.material hb N E‖ ≤ D * Real.sqrt N / (N:ℝ)^n

theorem stripFrequencyProximity_of_periodicQuasimodes (hn : 0 < n) (h : StripPeriodicQuasimodes n) :
    StripFrequencyProximity n := by
  intro b hb t ht
  obtain ⟨s,N₀,a,B,β,D,ha,hab,hβ,hD,hpairs⟩ := h b hb t ht
  have hM := s.lower_pos.trans_le ((s.background_bounds 0).1.trans (s.background_bounds 0).2)
  let θ := min 1 (2*s.upper⁻¹)
  let L := max 1 (2*s.lower⁻¹)
  let γ := (L*D+1)/(θ*(β/2))
  have hθ : 0 < θ := lt_min zero_lt_one (mul_pos (by norm_num) (inv_pos.mpr hM))
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  have hγ : 0 < γ := div_pos (by positivity) (by positivity)
  have hγeq : γ * (θ*(β/2)) = L*D+1 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨N₁,hN₁⟩ := exists_nat_gt (max (4*γ) (2*D/β) / a)
  refine ⟨s,max (max N₀ N₁) 1,a,B,B+4*γ,4*γ,ha,hab,by positivity,?_⟩
  intro N hN ω hw hω
  have h1 : 1 ≤ N := (le_max_right _ _).trans hN
  have h0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1r : 1 ≤ (N:ℝ) := by exact_mod_cast h1
  have hN₁' : (N₁:ℝ) ≤ N := by exact_mod_cast (show N₁ ≤ N by omega)
  have hgrowth : max (4*γ) (2*D/β) < ω := by
    have hrad := (div_lt_iff₀ ha).mp (hN₁.trans_le hN₁')
    exact (by simpa only [mul_comm (N:ℝ) a] using hrad : max (4*γ) (2*D/β) < a*N).trans_le hω.1
  have hωpos := (mul_pos ha h0).trans_le hω.1
  let x := Real.sqrt N / (N:ℝ)^n
  have hx : 0 < x := div_pos (Real.sqrt_pos.mpr h0) (pow_pos h0 _)
  have hx1 : x ≤ 1 := by
    apply (div_le_one (pow_pos h0 _)).mpr
    have hh : Real.sqrt N ≤ (N:ℝ) := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) h0.le).mp
      rw [Real.sq_sqrt h0.le]
      nlinarith
    exact hh.trans (by simpa only [pow_one] using pow_le_pow_right₀ h1r (show 1 ≤ n by omega))
  obtain ⟨H,F,E,G,hAlt,hF,hG,hH,herr⟩ := hpairs N (by omega) ω hw hω
  let f := ‖F-(ω:ℂ) • H‖
  let g := ‖G-(ω:ℂ) • s.material hb N E‖
  have hfg : f+g ≤ D*x := by simpa only [f,g,x,mul_div_assoc] using herr
  have hf : 0 ≤ f := norm_nonneg _
  have hga : 0 ≤ g := norm_nonneg _
  have hfD : f ≤ D := by linarith [mul_le_mul_of_nonneg_left hx1 hD]
  have hfω : f/ω ≤ β/2 := by
    apply (div_le_iff₀ hωpos).mpr
    have hlarge := (div_lt_iff₀ hβ).mp ((le_max_right _ _).trans_lt hgrowth)
    nlinarith
  have hleft : f+2*s.lower⁻¹*g ≤ L*D*x :=
    calc f+2*s.lower⁻¹*g ≤ L*f+L*g := add_le_add
           (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (2*s.lower⁻¹)) hf)
           (mul_le_mul_of_nonneg_right (le_max_right _ _) hga)
         _ = L*(f+g) := (mul_add ..).symm
         _ ≤ L*(D*x) := mul_le_mul_of_nonneg_left hfg hL
         _ = _ := (mul_assoc ..).symm
  let ε := γ*x/ω
  have hε : 0 < ε := div_pos (mul_pos hγ hx) hωpos
  have hεsmall : ε < 1/4 := by
    apply (div_lt_iff₀ hωpos).mpr
    have hγmax := (le_max_left _ _).trans_lt hgrowth
    linarith [mul_le_mul_of_nonneg_left hx1 hγ.le]
  have hscale : ε*(θ*ω) = γ*x*θ := by dsimp [ε]; field_simp
  have hres : f+2*s.lower⁻¹*g < ε*(θ*ω)*(‖H‖-f/ω) := by
    rw [hscale]
    calc _ ≤ L*D*x := hleft
         _ < (L*D+1)*x := by linarith
         _ = γ*x*θ*(β/2) := by rw [← hγeq]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨ν,hν,hd,hpair⟩ := Cell.exists_periodic_frequency_near_scalar_pair
    (s.measurable_coefficient hb N).aemeasurable s.lower_pos hM (s.coefficient_abs hb N)
    (.of_forall fun q => (s.coefficient_bounds hb N q).1) hωpos hε hεsmall hAlt hF hG hres
  have hd' : |ν-ω| ≤ 4*γ*x := hd.trans_eq (by dsimp [ε]; field_simp)
  have hνB : ν ≤ (B+4*γ)*N := by
    have ha' : ν-ω ≤ 4*γ*x := (le_abs_self _).trans hd'
    have hNx : x ≤ (N:ℝ) := hx1.trans h1r
    nlinarith [mul_le_mul_of_nonneg_left hNx (show 0 ≤ 4*γ by positivity),hω.2]
  exact ⟨ν,⟨hν,hνB,hpair⟩,by simpa only [abs_sub_comm ν ω,x,mul_div_assoc] using hd'⟩

theorem counterexample_of_stripPeriodicQuasimodes (hn : 2 ≤ n) (h : StripPeriodicQuasimodes n) :
    ContinuousDielectricCounterexample n :=
  counterexample_of_stripFrequencyProximity hn (stripFrequencyProximity_of_periodicQuasimodes (by omega) h)
end MaxwellND
