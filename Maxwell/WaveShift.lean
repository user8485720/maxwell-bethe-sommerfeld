import Maxwell.FiberStability

/-! # Stability of the cell curl graph under a wavevector shift -/

noncomputable section
namespace Maxwell.Fiber

open Set
open scoped ENNReal Topology

/-- The difference of two cell curl symbols is independent of the lattice mode. -/
theorem curl_wave_sub (a : ℝ) (k k' : Wave) (n : Lattice) (u : Polarization) :
    curl (wave a k' n) u - curl (wave a k n) u = curl (k' - k) u := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [curl, PiLp.sub_apply, wave, Pi.sub_apply] <;> ring

private theorem curl_norm_sq_le (q : Wave) (u : Polarization) :
    ‖curl q u‖ ^ 2 ≤ energy q * ‖u‖ ^ 2 := by
  rw [← curl_div_energy]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem cell_norm_sq_sum (u : CellL2) :
    HasSum (fun n => ‖u n‖ ^ 2) (‖u‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) u

private def shiftCoeffs (q : Wave) (u : CellL2) : CellL2 :=
  ⟨fun n => curl q (u n), (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2 <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact ((cell_norm_sq_sum u).summable.mul_left (energy q)).of_nonneg_of_le
      (fun _ => sq_nonneg _) (fun n => curl_norm_sq_le q (u n))⟩

private theorem shiftCoeffs_norm_le (q : Wave) (u : CellL2) :
    ‖shiftCoeffs q u‖ ≤ Real.sqrt (energy q) * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (energy_nonneg q), ← (cell_norm_sq_sum (shiftCoeffs q u)).tsum_eq,
    ← (cell_norm_sq_sum u).tsum_eq, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun n => curl_norm_sq_le q (u n))
    (cell_norm_sq_sum (shiftCoeffs q u)).summable ((cell_norm_sq_sum u).summable.mul_left _)

/-- The Fourier multiplier for a constant shift of the wavevector. -/
def curlShift (q : Wave) : CellL2 →L[ℂ] CellL2 :=
  ({ toFun := shiftCoeffs q
     map_add' := fun u v => Subtype.ext (funext fun n => (curlL q).map_add (u n) (v n))
     map_smul' := fun z u => Subtype.ext (funext fun n => (curlL q).map_smul z (u n)) } :
    CellL2 →ₗ[ℂ] CellL2).mkContinuous _ (shiftCoeffs_norm_le q)

@[simp] theorem curlShift_apply (q : Wave) (u : CellL2) (n : Lattice) :
    curlShift q u n = curl q (u n) := rfl

theorem norm_curlShift_le (q : Wave) :
    ‖curlShift q‖ ≤ Real.sqrt (energy q) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (shiftCoeffs_norm_le q)

private theorem norm_curlShift_apply_le (q : Wave) (u : CellL2) :
    ‖curlShift q u‖ ≤ Real.sqrt (energy q) * ‖u‖ :=
  ((curlShift q).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (norm_curlShift_le q) (norm_nonneg u))

/-- A two-field estimate for the cell curl at one wavevector. -/
def CellPairBound (a : ℝ) (k : Wave) (T : CellL2 →L[ℂ] CellL2) (z : ℂ) (C : ℝ) : Prop :=
  ∀ H E c d : CellL2, (∀ n, curl (wave a k n) (H n) = c n) →
    (∀ n, curl (wave a k n) (E n) = d n) →
    ‖H‖ + ‖E‖ ≤ C * (‖c - T E‖ + ‖d - z • H‖)

theorem cellCurl_add_shift {a : ℝ} {k : Wave} (k' : Wave) {u c : CellL2}
    (h : ∀ n, curl (wave a k n) (u n) = c n) :
    ∀ n, curl (wave a k' n) (u n) = (c + curlShift (k' - k) u) n := by
  intro n
  rw [lp.coeFn_add, Pi.add_apply, curlShift_apply, ← curl_wave_sub a k k', ← h n]
  abel

private theorem norm_add_shift_le (q : Wave) (c u v : CellL2) :
    ‖c + curlShift q u - v‖ ≤ ‖c - v‖ + Real.sqrt (energy q) * ‖u‖ := by
  rw [show c + curlShift q u - v = c - v + curlShift q u by abel]
  calc
    ‖c - v + curlShift q u‖ ≤ ‖c - v‖ + ‖curlShift q u‖ :=
      norm_add_le (c - v) (curlShift q u)
    _ ≤ _ := add_le_add (le_refl _) (norm_curlShift_apply_le q u)

/-- An estimate at one wavevector persists at nearby wavevectors by absorption. -/
theorem CellPairBound.of_nearby {a : ℝ} {k k' : Wave} {T : CellL2 →L[ℂ] CellL2}
    {z : ℂ} {C : ℝ} (h : CellPairBound a k T z C) (hC : 0 ≤ C)
    (hnear : C * Real.sqrt (energy (k - k')) ≤ 1 / 2) :
    CellPairBound a k' T z (2 * C) := by
  intro H E c d hc hd
  have h₁ := h H E _ _ (cellCurl_add_shift k hc) (cellCurl_add_shift k hd)
  have h₂ := norm_add_shift_le (k - k') c H (T E)
  have h₃ := norm_add_shift_le (k - k') d E (z • H)
  have hb := h₁.trans (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) hC)
  have he : C * Real.sqrt (energy (k - k')) * (‖H‖ + ‖E‖) ≤
      (1 / 2) * (‖H‖ + ‖E‖) := mul_le_mul_of_nonneg_right hnear (by positivity)
  nlinarith only [hb, he]

/-- Pointwise two-field estimates give one estimate on a compact set of wavevectors. -/
theorem exists_uniform_cellPairBound_on_compact {a : ℝ} {T : CellL2 →L[ℂ] CellL2}
    {z : ℂ} {K : Set Wave} (hK : IsCompact K)
    (h : ∀ k ∈ K, ∃ C : ℝ, 0 < C ∧ CellPairBound a k T z C) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ∈ K, CellPairBound a k T z C := by
  classical
  choose C hC hbound using fun k : K => h k k.property
  let U (k : K) : Set Wave := {k' | C k * Real.sqrt (energy ((k : Wave) - k')) < 1 / 2}
  have hUo (k : K) : IsOpen (U k) := by
    apply isOpen_lt _ continuous_const
    unfold energy
    fun_prop
  have hcover : K ⊆ ⋃ k : K, U k := by
    intro k hk
    refine mem_iUnion.mpr ⟨⟨k, hk⟩, ?_⟩
    change C ⟨k, hk⟩ * Real.sqrt (energy (k - k)) < 1 / 2
    norm_num [energy]
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U hUo hcover
  refine ⟨1 + ∑ k ∈ F, 2 * C k, ?_, ?_⟩
  · have hsum := Finset.sum_nonneg (s := F) (f := fun k => 2 * C k)
      (fun k _ => mul_nonneg (by norm_num) (hC k).le)
    linarith
  · intro k hk H E c d hc hd
    obtain ⟨q, hqF, hq⟩ := mem_iUnion₂.mp (hF hk)
    have hlocal := (hbound q).of_nearby (hC q).le (show
      C q * Real.sqrt (energy ((q : Wave) - k)) ≤ 1 / 2 from le_of_lt hq)
    refine (hlocal H E c d hc hd).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hqle := Finset.single_le_sum (s := F) (f := fun q => 2 * C q)
      (fun q _ => mul_nonneg (by norm_num) (hC q).le) hqF
    linarith

end Maxwell.Fiber
