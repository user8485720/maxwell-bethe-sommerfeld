import Maxwell.CellModes
import Maxwell.FiberStability

/-! # Physical cell modes from eigenvectors of the compact transverse inverse -/
noncomputable section
namespace Maxwell.Fiber
open Set Metric
open scoped InnerProductSpace

/-- All divergence-free cell Fourier coefficients, including the three constant
polarizations at zero momentum. -/
def cellSolenoidal (a : ℝ) (k : Wave) : Submodule ℂ CellL2 :=
  ⨅ n, ((dotL (wave a k n)).comp (modeL n)).ker

theorem mem_cellSolenoidal {a : ℝ} {k : Wave} {u : CellL2} :
    u ∈ cellSolenoidal a k ↔ ∀ n, dot (wave a k n) (u n) = 0 := Submodule.mem_iInf _

instance cellSolenoidal_complete (a : ℝ) (k : Wave) : CompleteSpace (cellSolenoidal a k) := by
  have h : IsClosed (cellSolenoidal a k : Set CellL2) := by
    simp only [cellSolenoidal, Submodule.coe_iInf]
    exact isClosed_iInter fun n => ((dotL (wave a k n)).comp (modeL n)).isClosed_ker
  exact h.completeSpace_coe

theorem CellCurl.output_solenoidal {a : ℝ} {k : Wave} {u c : CellL2}
    (hu : CellCurl a k u c) : c ∈ cellSolenoidal a k := by
  apply mem_cellSolenoidal.mpr
  intro n
  rw [← hu n]
  exact dot_curl _ _

private theorem cellCurl_single (a : ℝ) (k : Wave) (n : Lattice) (w : Polarization) :
    CellCurl a k (lp.single 2 n w) (lp.single 2 n (curl (wave a k n) w)) := by
  intro m
  by_cases he : m=n
  · subst m; simp
  · change curlL _ _ = _
    simp [Pi.single_eq_of_ne he]

theorem cellSolenoidal_orthogonal_curl_zero {a : ℝ} {k : Wave} {u : CellL2}
    (h : u ∈ (cellSolenoidal a k)ᗮ) : CellCurl a k u 0 := by
  intro n
  apply ext_inner_left ℂ
  intro w
  rw [← curl_symmetric]
  have ht := Submodule.inner_right_of_mem_orthogonal ((cellCurl_single a k n w).output_solenoidal) h
  simpa only [lp.inner_single_left, lp.coeFn_zero, Pi.zero_apply, inner_zero_right] using ht

/-- Orthogonal projection onto the full divergence-free space preserves weak curl. -/
theorem CellCurl.project_solenoidal {a : ℝ} {k : Wave} {u c : CellL2} (h : CellCurl a k u c) :
    TransverseCurl a k ((cellSolenoidal a k).starProjection u) c := by
  have hh := cellSolenoidal_orthogonal_curl_zero ((cellSolenoidal a k).sub_starProjection_mem_orthogonal u)
  have ht := mem_cellSolenoidal.mp ((cellSolenoidal a k).starProjection_apply_mem u)
  intro n
  refine ⟨ht n, ?_⟩
  have hg := h.sub hh
  simpa only [sub_sub_cancel, sub_zero] using hg n

/-- The physical inverse at minus one is compact and self-adjoint, including
when the reciprocal material is only bounded and measurable on the cell. -/
theorem exists_compact_transverse_resolvent {a : ℝ} (ha : 0 < a) (k : Wave)
    (T : CellL2 →L[ℂ] CellL2) (hsa : IsSelfAdjoint T) {b : ℝ} (hb : 0 < b)
    (hT : ∀ c, b*‖c‖^2 ≤ (inner ℂ c (T c)).re) :
    ∃ R : CellL2 →L[ℂ] CellL2, IsCompactOperator R ∧ IsSelfAdjoint R ∧
      ∀ f, SolvesTransverseForm a k T (R f) f := by
  obtain ⟨R,hR⟩ := exists_transverse_form_inverse a k T hb hT
  refine ⟨R,?_,transverse_form_symmetry hsa hR,hR⟩
  apply (isCompactOperator_iff_image_closedBall_subset_compact R.toLinearMap zero_lt_one).mpr
  refine ⟨_,compact_closure_transverse_formBall ha k (Real.sqrt_nonneg (1+b⁻¹)),?_⟩
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨c,hc,hbnd⟩ := graph_form_bound hb hT (hR f)
  apply subset_closure
  refine ⟨c,hc,?_⟩
  have hf' : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hf
  rw [Real.sq_sqrt (by positivity : 0 ≤ 1+b⁻¹)]
  exact hbnd.trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hf') (by positivity)).trans_eq (mul_one _))

/-- A variational solution with solenoidal source has a second full weak curl. -/
theorem full_curl_of_transverse_form {a : ℝ} {k : Wave} {T : CellL2 →L[ℂ] CellL2}
    {u f c : CellL2} (hf : f ∈ cellSolenoidal a k) (hc : TransverseCurl a k u c)
    (hform : ∀ v d, TransverseCurl a k v d → inner ℂ v u + inner ℂ d (T c) = inner ℂ v f) :
    CellCurl a k (T c) (f-u) := by
  let S := cellSolenoidal a k
  have hu : u ∈ S := mem_cellSolenoidal.mpr fun n => (hc n).1
  intro n
  apply ext_inner_left ℂ
  intro w
  let v : CellL2 := lp.single 2 n w
  let d : CellL2 := lp.single 2 n (curl (wave a k n) w)
  have h := hform (S.starProjection v) d (cellCurl_single a k n w).project_solenoidal
  rw [S.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.mpr hu,
    S.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.mpr hf] at h
  rw [← curl_symmetric, show (f-u) n = f n - u n from rfl, inner_sub_right]
  simpa only [v,d,lp.inner_single_left] using eq_sub_of_add_eq' h

/-- A nonzero eigenvalue of the compact transverse solution operator gives an
actual electric-magnetic Maxwell eigenpair at squared energy s⁻¹−1. -/
theorem cellMode_of_transverse_resolvent_eigen {a : ℝ} {k : Wave} {A T R : CellL2 →L[ℂ] CellL2}
    (hAT : ∀ x, A (T x) = x) (hR : ∀ f, SolvesTransverseForm a k T (R f) f)
    {s : ℝ} (hs : s ≠ 0) {v : CellL2} (hv : v ≠ 0) (he : R v = (s:ℂ) • v) :
    ¬ NoCellMode a k A ((s⁻¹-1 : ℝ) : ℂ) := by
  obtain ⟨c,hc,hform⟩ := hR v
  have hu : R v ∈ cellSolenoidal a k := mem_cellSolenoidal.mpr fun n => (hc n).1
  have hsC : (s:ℂ) ≠ 0 := by exact_mod_cast hs
  have hmem : v ∈ cellSolenoidal a k := by
    rw [he] at hu
    simpa only [inv_smul_smul₀ hsC] using (cellSolenoidal a k).smul_mem ((s:ℂ)⁻¹) hu
  have hc₂ := full_curl_of_transverse_form hmem hc hform
  have hid : ((s⁻¹-1:ℝ):ℂ) • R v = v-R v := by
    rw [he, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one, sub_smul,
      inv_smul_smul₀ hsC, one_smul]
  rw [← hid] at hc₂
  intro hn
  have hfirst : CellCurl a k (R v) (A (T c)) := by rw [hAT]; exact fun n => (hc n).2
  have hrv := (hn (R v) (T c) hfirst hc₂).1
  rw [he] at hrv
  exact hv ((smul_eq_zero.mp hrv).resolve_left hsC)

end Maxwell.Fiber
