import MaxwellND.CellProjection
import MaxwellND.GapTransfer

/-! Uniform first-order magnetic estimates from absence of exact Bloch pairs. -/
noncomputable section
namespace MaxwellND.Cell
open Set Filter Topology
open scoped InnerProductSpace BigOperators
variable {n : ℕ}

private theorem scale_graph {k : Symbol.Wavevector n} {H F : Magnetic n} {E D : Electric n}
    (s : ℂ) (hD : Codifferential k H D) (hF : Exterior k E F) :
    Codifferential k (s • H) (s • D) ∧ Exterior k (s • E) (s • F) := by
  constructor
  · intro q
    change codifferentialMode (wave k q) (s • H q) = s • D q
    rw [map_smul, hD q]
  · intro q
    change exteriorMode (wave k q) (s • E q) = s • F q
    rw [map_smul, hF q]

private theorem normalized_failure {k : Symbol.Wavevector n} {z : ℝ}
    (A : Electric n →L[ℂ] Electric n) {H F : Magnetic n} {E D : Electric n}
    (hAlt : ∀ q, Alternating (H q)) (hD : Codifferential k H D) (hF : Exterior k E F)
    {t : ℝ} (ht : 0 < t) (hbad : t * (‖D-A E‖ + ‖F-(z : ℂ) • H‖) < ‖H‖) :
    ∃ (U V : Magnetic n) (G C : Electric n), (∀ q, Alternating (U q)) ∧
      Codifferential k U C ∧ Exterior k G V ∧ ‖U‖ = 1 ∧
      ‖C-A G‖ + ‖V-(z : ℂ) • U‖ ≤ 1/t := by
  have hpos : 0 < ‖H‖ := (mul_nonneg ht.le (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans_lt hbad
  let s : ℂ := (‖H‖⁻¹ : ℝ)
  have hs : ‖s‖ = ‖H‖⁻¹ := by simp [s]
  have hh := scale_graph s hD hF
  refine ⟨s • H, s • F, s • E, s • D, ?_, hh.1, hh.2, ?_, ?_⟩
  · intro q i j
    change s * (H q (j,i)) = -(s * H q (i,j))
    rw [hAlt q i j, mul_neg]
  · rw [norm_smul, hs, inv_mul_cancel₀ hpos.ne']
  · rw [map_smul, smul_comm (z : ℂ) s H, ← smul_sub, ← smul_sub]
    simp only [norm_smul, hs, ← mul_add]
    rw [inv_mul_eq_div]
    exact (div_le_div_iff₀ hpos ht).mpr (by linarith [mul_comm t (‖D - A E‖ + ‖F - (z : ℂ) • H‖)])

/-- Coercivity bounds the electric field of a magnetically normalized approximate
pair. Both defect norms may be as large as one. -/
private theorem electric_bound {k : Symbol.Wavevector n} {A : Electric n →L[ℂ] Electric n}
    {m b z : ℝ} (hm : 0 < m) (hz : |z| ≤ b)
    (hc : ∀ v, m * ‖v‖^2 ≤ (inner ℂ (A v) v).re)
    {H F : Magnetic n} {E D : Electric n} (hAlt : ∀ q, Alternating (H q))
    (hD : Codifferential k H D) (hF : Exterior k E F) (hn : ‖H‖ = 1)
    (hr : ‖D-A E‖ + ‖F-(z : ℂ) • H‖ ≤ 1) : ‖E‖ ≤ max 1 ((b+2)/m) := by
  have h₁ : ‖D - A E‖ ≤ 1 := (le_add_of_nonneg_right (norm_nonneg _)).trans hr
  have h₂ : ‖F - (z : ℂ) • H‖ ≤ 1 := (le_add_of_nonneg_left (norm_nonneg _)).trans hr
  have hnF : ‖F‖ ≤ 1+b := by
    calc
      ‖F‖ = ‖(F-(z : ℂ)•H)+(z : ℂ)•H‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by rw [norm_smul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact add_le_add h₂ hz
  have hd := congrArg Complex.re (green hAlt hF hD)
  have hpair : 2 * (inner ℂ D E).re ≤ 1+b := by
    have hR : (inner ℂ H F).re ≤ 1+b :=
      (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by rwa [hn,one_mul]))
    have he : (inner ℂ H F).re = 2 * (inner ℂ D E).re := by
      simpa [Complex.mul_re] using hd
    rwa [he] at hR
  have heq : (inner ℂ (A E) E).re =
      (inner ℂ D E).re + (inner ℂ (A E-D) E).re := by
    rw [inner_sub_left, Complex.sub_re]; ring
  have her := (Complex.re_le_norm (inner ℂ (A E-D) E)).trans (norm_inner_le_norm _ _)
  rw [norm_sub_rev (A E) D] at her
  have hprod := (mul_le_mul_of_nonneg_right h₁ (norm_nonneg E))
  rw [one_mul] at hprod
  have h := hc E
  rw [heq] at h
  by_cases hsmall : ‖E‖ ≤ 1
  · exact hsmall.trans (le_max_left _ _)
  · have e : 1 < ‖E‖ := lt_of_not_ge hsmall
    have hnonneg : 0 ≤ b+1 := by linarith [abs_nonneg z]
    have hmul := mul_le_mul_of_nonneg_right e.le hnonneg
    have hq : m * ‖E‖^2 ≤ (b+2) * ‖E‖ := by nlinarith only [h, hpair, her, hprod, hmul, hnonneg]
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ hm).mpr
    exact le_of_mul_le_mul_right (by nlinarith only [hq] : (‖E‖ * m)*‖E‖ ≤ (b+2)*‖E‖) (zero_lt_one.trans e)

/-- No exact modes on a compact positive-energy window imply a uniform
estimate on the full first-order graph with alternating magnetic fields. -/
theorem exists_uniform_pair_estimate (A : Electric n →L[ℂ] Electric n)
    (hsa : IsSelfAdjoint A) {m : ℝ} (hm : 0 < m)
    (hco : ∀ v, m * ‖v‖ ^ 2 ≤ (inner ℂ (A v) v).re)
    {K : Set (Symbol.Wavevector n)} (hK : IsCompact K) {a b : ℝ} (ha : 0 < a)
    (hex : ∀ k ∈ K, ∀ z ∈ Icc a b, ∀ H E, Pair k A z H E → H = 0 ∧ E = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ∈ K, ∀ z ∈ Icc a b,
      ∀ (H F : Magnetic n) (E D : Electric n),
        (∀ q, Alternating (H q)) → Codifferential k H D → Exterior k E F →
        ‖H‖ ≤ C * (‖D - A E‖ + ‖F - (z : ℂ) • H‖) := by
  classical
  by_contra hfail
  have hbad (j : ℕ) : ∃ k ∈ K, ∃ z ∈ Icc a b,
      ∃ (H F : Magnetic n) (E D : Electric n),
        (∀ q, Alternating (H q)) ∧ Codifferential k H D ∧ Exterior k E F ∧
        ((j : ℝ) + 1) * (‖D - A E‖ + ‖F - (z : ℂ) • H‖) < ‖H‖ := by
    have hh := (not_exists.mp hfail) ((j : ℝ) + 1)
    push_neg at hh
    exact hh (by positivity)
  choose k hk z hz H F E D halt hD hF hbad' using hbad
  choose B W G C hAlt hC hW hnorm hsmall using
    fun j => normalized_failure A (halt j) (hD j) (hF j) (by positivity) (hbad' j)
  have hres_tendsto : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    have hsucc := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h := tendsto_inv_atTop_zero.comp hsucc
    change Tendsto (fun j : ℕ => (((j + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) at h
    simpa only [one_div, Nat.cast_add, Nat.cast_one] using h
  have hr : Tendsto (fun j => C j - A (G j)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hsmall j)) hres_tendsto
  have hs : Tendsto (fun j => W j - (z j : ℂ) • B j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hsmall j)) hres_tendsto
  have hzabs (j : ℕ) : |z j| = z j := abs_of_pos (ha.trans_le (hz j).1)
  have hsmall₁ (j : ℕ) : ‖C j - A (G j)‖ + ‖W j - (z j : ℂ) • B j‖ ≤ 1 := by
    apply (hsmall j).trans
    apply (div_le_iff₀ (by positivity : 0 < (j : ℝ) + 1)).2
    rw [one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg j)
  let R := max 1 ((b + 2) / m)
  have hGnorm (j : ℕ) : ‖G j‖ ≤ R :=
    electric_bound hm (by rw [hzabs]; exact (hz j).2) hco (hAlt j) (hC j) (hW j)
      (hnorm j) (hsmall₁ j)
  let M := max 1 (‖A‖ * R + 1)
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have hCnorm (j : ℕ) : ‖C j‖ ≤ M := by
    have h₁ : ‖C j - A (G j)‖ ≤ 1 :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hsmall₁ j)
    calc
      ‖C j‖ = ‖(C j - A (G j)) + A (G j)‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1 + ‖A‖ * R := add_le_add h₁
        ((A.le_opNorm (G j)).trans (mul_le_mul_of_nonneg_left (hGnorm j) (norm_nonneg _)))
      _ = ‖A‖ * R + 1 := add_comm _ _
      _ ≤ M := le_max_right _ _
  obtain ⟨L,hKL⟩ := hK.isBounded.subset_closedBall (0 : Symbol.Wavevector n)
  have hkL (j : ℕ) (i : Fin n) : |k j i| ≤ L := by
    have hh := hKL (hk j)
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    have hle : |k j i| ≤ ‖k j‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (k j) i
    exact hle.trans hh
  obtain ⟨p,hp,φ,hφ,hpconv⟩ := (hK.prod isCompact_Icc).tendsto_subseq
    (fun j => show (k j, z j) ∈ K ×ˢ Icc a b from ⟨hk j,hz j⟩)
  have hk₀ : Tendsto (k ∘ φ) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hpconv
  have hz₀ : Tendsto (z ∘ φ) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hpconv
  obtain ⟨U,ψ,hψ,hU⟩ := exists_strong_subsequence_approximate L M a hM ha
    (k ∘ φ) (fun j => (z (φ j) : ℂ)) (B ∘ φ) (W ∘ φ) (G ∘ φ) (C ∘ φ)
    (fun j i => hkL _ _)
    (fun j => by rw [Complex.norm_real, Real.norm_eq_abs, hzabs]; exact (hz _).1)
    (fun j => hAlt _) (fun j => hC _) (fun j => hW _)
    (fun j => by rw [Function.comp_apply, hnorm]; exact le_max_left _ _)
    (fun j => hCnorm _) (hs.comp hφ.tendsto_atTop)
  obtain ⟨V,σ,hσ,hV⟩ := exists_weak_electric_subsequence (G ∘ φ ∘ ψ) R (fun j => hGnorm _)
  let τ := φ ∘ ψ ∘ σ
  have hψσ := hψ.tendsto_atTop.comp hσ.tendsto_atTop
  have hτ := hφ.tendsto_atTop.comp hψσ
  have hku : Tendsto (k ∘ τ) atTop (𝓝 p.1) := hk₀.comp hψσ
  have hzu : Tendsto (z ∘ τ) atTop (𝓝 p.2) := hz₀.comp hψσ
  have hBu : Tendsto (B ∘ τ) atTop (𝓝 U) := hU.comp hσ.tendsto_atTop
  have hnU : ‖U‖ = 1 := by
    apply tendsto_nhds_unique hBu.norm
    simpa only [Function.comp_apply, hnorm] using (tendsto_const_nhds (x := (1 : ℝ)))
  have hCu (v : Electric n) :
      Tendsto (fun j => inner ℂ v (C (τ j))) atTop (𝓝 (inner ℂ v (A V))) := by
    have hr' : Tendsto (fun j => inner ℂ v (C (τ j) - A (G (τ j)))) atTop
        (𝓝 (inner ℂ v 0)) := ((innerSL ℂ v).continuous.tendsto 0).comp (hr.comp hτ)
    have hs' : Tendsto (fun j => inner ℂ (A v) (G (τ j))) atTop (𝓝 (inner ℂ (A v) V)) :=
      hV (A v)
    have heq (j : ℕ) : inner ℂ v (C (τ j) - A (G (τ j))) + inner ℂ (A v) (G (τ j))
        = inner ℂ v (C (τ j)) := by
      have hsym : inner ℂ (A v) (G (τ j)) = inner ℂ v (A (G (τ j))) :=
        hsa.isSymmetric v (G (τ j))
      rw [inner_sub_right, hsym, sub_add_cancel]
    have hsymV : inner ℂ (A v) V = inner ℂ v (A V) := hsa.isSymmetric v V
    simpa only [heq, inner_zero_right, zero_add, hsymV] using hr'.add hs'
  have hWu : Tendsto (W ∘ τ) atTop (𝓝 ((p.2 : ℂ) • U)) := by
    have hscale : Tendsto (fun j => (z (τ j) : ℂ) • B (τ j)) atTop (𝓝 ((p.2 : ℂ) • U)) :=
      ((Complex.continuous_ofReal.tendsto p.2).comp hzu).smul hBu
    have hs' : Tendsto (fun j => W (τ j) - (z (τ j) : ℂ) • B (τ j)) atTop (𝓝 0) :=
      hs.comp hτ
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hs'.add hscale
  have hlim : Pair p.1 A p.2 U V := by
    refine ⟨codifferential_limit_moving hku hCu hBu (fun j => hC _), ?_⟩
    have hext := exterior_limit_moving (z := fun _ => (1 : ℝ)) (z₀ := 1)
      hku tendsto_const_nhds hV hWu (fun j => by simpa using hW (τ j))
    simpa using hext
  have hzero := (hex p.1 hp.1 p.2 hp.2 U V hlim).1
  simp [hzero] at hnU

end MaxwellND.Cell
