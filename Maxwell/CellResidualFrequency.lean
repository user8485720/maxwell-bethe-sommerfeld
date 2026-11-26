import Maxwell.CellVariationalDefect
import Maxwell.CompactResidual

/-! # Exact cell frequencies from quantitative variational defects -/

noncomputable section
namespace Maxwell.Fiber

open scoped InnerProductSpace

/-- A strict relative residual for the shifted inverse yields an exact positive
frequency. The inverse spectral tolerance is scaled by the shift before
converting from squared energy to frequency. -/
theorem exists_cellMode_near_of_transverse_residual {a : ℝ} {k : Wave}
    {A T R : CellL2 →L[ℂ] CellL2}
    (hAT : ∀ x, A (T x) = x) (hR : ∀ f, SolvesTransverseForm a k T (R f) f)
    (hcomp : IsCompactOperator R) (hsa : IsSelfAdjoint R)
    (x : CellL2) {ω ε : ℝ} (hω : 0 < ω) (hε : 0 < ε) (hsmall : ε < 1/2)
    (henergy : 2 * (1+ω^2) * ε < ω^2)
    (hres : ‖x - ((1+ω^2 : ℝ) : ℂ) • R x‖ < ε * ‖x‖) :
    ∃ ν : ℝ, 0 < ν ∧ |ν-ω| ≤ 2 * (1+ω^2) * ε / ω ∧
      ¬ NoCellMode a k A ((ν^2 : ℝ) : ℂ) := by
  let m : ℝ := 1 + ω^2
  let r := m⁻¹
  let δ := r * ε
  have hm : 0 < m := by dsimp [m]; positivity
  have hr : 0 < r := inv_pos.mpr hm
  have hδ : 0 < δ := mul_pos hr hε
  have hδr : δ < r := by
    simpa only [δ, mul_one] using mul_lt_mul_of_pos_left
      (hsmall.trans (by norm_num : (1/2 : ℝ) < 1)) hr
  have hrm : r * m = 1 := inv_mul_cancel₀ hm.ne'
  have hrmC : (r : ℂ) * (m : ℂ) = 1 := by exact_mod_cast hrm
  have hidentity : R x - (r : ℂ) • x = -((r : ℂ) • (x - (m : ℂ) • R x)) := by
    rw [smul_sub, smul_smul, hrmC, one_smul]
    abel
  have hres' : ‖R x - (r : ℂ) • x‖ < δ * ‖x‖ := by
    rw [hidentity, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    change ‖x - (m : ℂ) • R x‖ < ε * ‖x‖ at hres
    simpa only [δ, mul_assoc] using mul_lt_mul_of_pos_left hres hr
  obtain ⟨s, hsabs, v, hv, he⟩ :=
    Maxwell.exists_eigenvalue_near_of_compact_selfAdjoint_residual R hcomp hsa x hδ hδr hres'
  have hhalfs : r/2 < s := by
    have hh := (abs_lt.mp hsabs).1
    have hh' := mul_lt_mul_of_pos_left hsmall hr
    dsimp only [δ] at hh
    linarith
  have hs : 0 < s := (half_pos hr).trans hhalfs
  have hri : r⁻¹ = m := inv_inv _
  have hdiff : |s⁻¹-1-ω^2| < 2*m*ε := by
    have heq : s⁻¹ - 1 - ω^2 = (r-s) / (s*r) := by
      calc
        _ = s⁻¹ - r⁻¹ := by rw [hri]; dsimp [m]; ring
        _ = _ := by field_simp [hs.ne', hr.ne']
    rw [heq, abs_div, abs_sub_comm, abs_of_pos (mul_pos hs hr)]
    calc
      |s-r| / (s*r) < δ / (s*r) := (div_lt_div_iff_of_pos_right (mul_pos hs hr)).mpr hsabs
      _ = ε / s := by dsimp only [δ]; field_simp [hs.ne', hr.ne']
      _ ≤ ε / (r/2) := div_le_div_of_nonneg_left hε.le (half_pos hr) hhalfs.le
      _ = 2*m*ε := by rw [show ε / (r/2) = 2 * r⁻¹ * ε by
        field_simp [hr.ne'], hri]
  let E := s⁻¹ - 1
  have hE : 0 < E := by
    have hlow := (abs_lt.mp hdiff).1
    change 2*m*ε < ω^2 at henergy
    dsimp only [E]
    linarith
  let ν := Real.sqrt E
  have hν : 0 < ν := Real.sqrt_pos.mpr hE
  have hνsq : ν^2 = E := Real.sq_sqrt hE.le
  have hfactor : |ν-ω| * (ν+ω) = |ν^2-ω^2| := by
    rw [← abs_of_pos (add_pos hν hω), ← abs_mul]
    congr 1
    ring
  have hfreq : |ν-ω| ≤ 2*m*ε/ω := by
    apply (le_div_iff₀ hω).mpr
    calc
      |ν-ω| * ω ≤ |ν-ω| * (ν+ω) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hν.le) (abs_nonneg _)
      _ = |ν^2-ω^2| := hfactor
      _ ≤ 2*m*ε := by rw [hνsq]; exact hdiff.le
  refine ⟨ν, hν, hfreq, ?_⟩
  rw [hνsq]
  exact cellMode_of_transverse_resolvent_eigen hAT hR hs.ne' hv he

/-- A cutoff pair with a nonvanishing magnetic norm and sufficiently small
curl defects has a nearby exact periodic-cell frequency. The second defect
controls the loss when projecting the magnetic field to the solenoidal space. -/
theorem exists_cellMode_near_of_pair_defect {a : ℝ} (ha : 0 < a) {k : Wave}
    {A T : CellL2 →L[ℂ] CellL2}
    (hAT : ∀ x, A (T x) = x) (hTA : ∀ x, T (A x) = x) (hTsa : IsSelfAdjoint T)
    {b : ℝ} (hb : 0 < b) (hT : ∀ c, b*‖c‖^2 ≤ (inner ℂ c (T c)).re)
    {ω ε : ℝ} (hω : 0 < ω) (hε : 0 < ε) (hsmall : ε < 1/2)
    (henergy : 2 * (1+ω^2) * ε < ω^2)
    {H E c d : CellL2} (hc : CellCurl a k H c) (hd : CellCurl a k E d)
    (hres : 2*‖d - ((ω^2 : ℝ) : ℂ) • H‖ + (‖T‖ / Real.sqrt b)*‖c - A E‖ <
      ε * (‖H‖ - ‖d - ((ω^2 : ℝ) : ℂ) • H‖ / ω^2)) :
    ∃ ν : ℝ, 0 < ν ∧ |ν-ω| ≤ 2 * (1+ω^2) * ε / ω ∧
      ¬ NoCellMode a k A ((ν^2 : ℝ) : ℂ) := by
  obtain ⟨R, hRc, hRs, hR⟩ := exists_compact_transverse_resolvent ha k T hTsa hb hT
  let x := (cellSolenoidal a k).starProjection H
  have hz : 0 < ω^2 := pow_pos hω _
  obtain ⟨herr, hdist⟩ := cellVariational_defect hTA hR hb hT hz hc hd
  change ‖x - ((1+ω^2 : ℝ) : ℂ) • R x‖ ≤
    2*‖d - ((ω^2 : ℝ) : ℂ) • H‖ + (‖T‖ / Real.sqrt b)*‖c - A E‖ at herr
  change ω^2 * ‖H-x‖ ≤ ‖d - ((ω^2 : ℝ) : ℂ) • H‖ at hdist
  have hdist' : ‖H-x‖ ≤ ‖d - ((ω^2 : ℝ) : ℂ) • H‖ / ω^2 :=
    (le_div_iff₀ hz).mpr (by simpa only [mul_comm] using hdist)
  have hnorm : ‖H‖ ≤ ‖x‖ + ‖H-x‖ := by
    simpa only [add_sub_cancel] using norm_add_le x (H-x)
  have hx : ‖H‖ - ‖d - ((ω^2 : ℝ) : ℂ) • H‖ / ω^2 ≤ ‖x‖ := by
    linarith
  exact exists_cellMode_near_of_transverse_residual hAT hR hRc hRs x hω hε hsmall henergy
    (herr.trans_lt (hres.trans_le (mul_le_mul_of_nonneg_left hx hε.le)))

end Maxwell.Fiber
