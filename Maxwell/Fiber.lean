import Maxwell.Bloch

/-!
# Maxwell fibers in cell Fourier coordinates

For reciprocal lattice spacing `a = 2π/T` and quasimomentum `k`, the mode
indexed by `n ∈ ℤ³` has physical wavevector `a n + k`. We use the Hilbert
norm on its complex three-vector of amplitudes. The zero wavevector is included.
-/

noncomputable section
namespace Maxwell.Fiber

open Filter Set
open scoped Topology

abbrev Axis := Fin 3
abbrev Lattice := Axis → ℤ
abbrev Wave := Axis → ℝ
abbrev Polarization := EuclideanSpace ℂ Axis
abbrev CellL2 := lp (fun _ : Lattice => Polarization) 2

/-- The covariant derivative on the `n`th plane wave is multiplication by `i q`. -/
def wave (a : ℝ) (k : Wave) (n : Lattice) : Wave := fun j => a * (n j : ℝ) + k j

def energy (q : Wave) : ℝ := ∑ j, (q j) ^ 2

def dot (q : Wave) (u : Polarization) : ℂ := ∑ j, (q j : ℂ) * u j

/-- The Hermitian Fourier symbol of curl. -/
def curl (q : Wave) (u : Polarization) : Polarization := WithLp.toLp 2 ![
  Complex.I * (q 1 * u 2 - q 2 * u 1),
  Complex.I * (q 2 * u 0 - q 0 * u 2),
  Complex.I * (q 0 * u 1 - q 1 * u 0)]

theorem energy_nonneg (q : Wave) : 0 ≤ energy q := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dot_curl (q : Wave) (u : Polarization) : dot q (curl q u) = 0 := by
  simp [dot, curl, Fin.sum_univ_three]
  ring

/-- The full curl--div identity, before imposing the transverse constraint. -/
theorem curl_curl_apply (q : Wave) (u : Polarization) (j : Axis) :
    curl q (curl q u) j = (energy q : ℂ) * u j - (q j : ℂ) * dot q u := by
  fin_cases j <;> simp [curl, energy, dot, Fin.sum_univ_three] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The free magnetic symbol on every transverse polarization is scalar. -/
theorem curl_curl_transverse (q : Wave) (u : Polarization) (h : dot q u = 0) :
    curl q (curl q u) = (energy q : ℂ) • u := by
  apply PiLp.ext
  intro j
  simp [curl_curl_apply, h]

theorem curl_div_energy (q : Wave) (u : Polarization) :
    ‖curl q u‖ ^ 2 + ‖dot q u‖ ^ 2 = energy q * ‖u‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, curl, dot, energy, Fin.sum_univ_three, Complex.sq_norm,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im]
  ring

theorem transverse_energy (q : Wave) (u : Polarization) (h : dot q u = 0) :
    ‖curl q u‖ ^ 2 = energy q * ‖u‖ ^ 2 := by simpa [h] using curl_div_energy q u

/-- A physical energy cutoff contains only finitely many reciprocal lattice modes. -/
theorem finite_energy_sublevel {a : ℝ} (ha : 0 < a) (k : Wave) (R : ℝ) :
    {n : Lattice | energy (wave a k n) ≤ R}.Finite := by
  let lo : Axis → ℤ := fun j => ⌈(-Real.sqrt R - k j) / a⌉
  let hi : Axis → ℤ := fun j => ⌊(Real.sqrt R - k j) / a⌋
  refine (Set.Finite.pi' (fun j => Set.finite_Icc (lo j) (hi j))).subset ?_
  intro n hn j
  change energy (wave a k n) ≤ R at hn
  have hR := (energy_nonneg (wave a k n)).trans hn
  have hq : (wave a k n j) ^ 2 ≤ R :=
    (Finset.single_le_sum (s := Finset.univ) (f := fun i => (wave a k n i) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hn
  have hb := Real.sq_sqrt hR
  have hs := Real.sqrt_nonneg R
  have habs : |wave a k n j| ≤ Real.sqrt R := by
    rw [← sq_le_sq₀ (abs_nonneg _) hs, sq_abs]
    linarith
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  unfold wave at hlo hhi
  exact ⟨Int.ceil_le.mpr ((div_le_iff₀ ha).2 (by linarith)),
    Int.le_floor.mpr ((le_div_iff₀ ha).2 (by linarith))⟩

private theorem hasSum_norm_sq (u : CellL2) :
    HasSum (fun n : Lattice => ‖u n‖ ^ 2) (‖u‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) u

private theorem norm_le_of_modes {u v : CellL2} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, ‖u n‖ ≤ C * ‖v n‖) : ‖u‖ ≤ C * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow]
  apply hasSum_le _ (hasSum_norm_sq u) ((hasSum_norm_sq v).mul_left (C ^ 2))
  intro n
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h n) 2

/-- Multiplication by a real contraction on the lattice amplitudes. -/
def diagonal (w : Lattice → ℝ) (hw : ∀ n, |w n| ≤ 1) : CellL2 →L[ℂ] CellL2 := by
  let D : CellL2 →ₗ[ℂ] CellL2 := {
    toFun := fun u => ⟨fun n => (w n : ℂ) • u n, by
      apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hasSum_norm_sq u).summable
      intro n
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, one_mul] using
        mul_le_mul_of_nonneg_right (hw n) (norm_nonneg (u n))⟩
    map_add' := fun u v => lp.ext (funext fun n => smul_add _ _ _)
    map_smul' := fun c u => lp.ext (funext fun n => smul_comm (w n : ℂ) c (u n)) }
  apply D.mkContinuous 1
  intro u
  apply norm_le_of_modes zero_le_one
  intro n
  change ‖(w n : ℂ) • u n‖ ≤ 1 * ‖u n‖
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_right (hw n) (norm_nonneg (u n))

@[simp] theorem diagonal_apply (w : Lattice → ℝ) (hw : ∀ n, |w n| ≤ 1)
    (u : CellL2) (n : Lattice) : diagonal w hw u n = (w n : ℂ) • u n := rfl

private def evaluate (n : Lattice) : CellL2 →L[ℂ] Polarization :=
  LinearMap.mkContinuous (⟨⟨fun u => u n, fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
    CellL2 →ₗ[ℂ] Polarization) 1 (fun u => by simpa using lp.norm_apply_le_norm (by norm_num) u n)

/-- Truncation to a finite set of Fourier modes, with its finite-dimensional factorization. -/
def truncate (s : Finset Lattice) : CellL2 →L[ℂ] CellL2 :=
  ∑ n ∈ s, (lp.singleContinuousLinearMap ℂ (fun _ : Lattice => Polarization) 2 n).comp (evaluate n)

theorem truncate_apply (s : Finset Lattice) (u : CellL2) (n : Lattice) :
    truncate s u n = if n ∈ s then u n else 0 := by
  classical
  simp only [truncate, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply, lp.coeFn_sum, Finset.sum_apply, lp.single_apply]
  change (∑ i ∈ s, Pi.single i (u i) n) = _
  by_cases hn : n ∈ s
  · rw [if_pos hn, Finset.sum_eq_single_of_mem n hn]
    · simp
    · intro i _ hi
      exact Pi.single_eq_of_ne (Ne.symm hi) _
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro i hi
    exact Pi.single_eq_of_ne (show n ≠ i from fun h => hn (h.symm ▸ hi)) _

private theorem compact_single (n : Lattice) : IsCompactOperator
    (lp.singleContinuousLinearMap ℂ (fun _ : Lattice => Polarization) 2 n) := by
  let J := lp.singleContinuousLinearMap ℂ (fun _ : Lattice => Polarization) 2 n
  apply (isCompactOperator_iff_image_closedBall_subset_compact J.toLinearMap zero_lt_one).2
  exact ⟨_, (isCompact_closedBall (0 : Polarization) 1).image J.continuous, Subset.rfl⟩

theorem compact_truncate (s : Finset Lattice) : IsCompactOperator (truncate s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [truncate] using (isCompactOperator_zero (M₁ := CellL2) (M₂ := CellL2))
  | insert n s hn ih =>
    have h := (compact_single n).comp_clm (evaluate n)
    unfold truncate
    rw [Finset.sum_insert hn]
    exact h.add ih

/-- The discarded tail costs at most the largest discarded multiplier, in operator norm. -/
theorem diagonal_tail_bound (w : Lattice → ℝ) (hw : ∀ n, |w n| ≤ 1)
    (s : Finset Lattice) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ n ∉ s, |w n| ≤ δ) :
    ‖diagonal w hw - (truncate s).comp (diagonal w hw)‖ ≤ δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hδ
  intro u
  apply norm_le_of_modes hδ
  intro n
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    lp.coeFn_sub, Pi.sub_apply, truncate_apply, diagonal_apply]
  by_cases hn : n ∈ s
  · simp [hn, mul_nonneg hδ (norm_nonneg _)]
  · simp only [if_neg hn, sub_zero, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h n hn) (norm_nonneg _)

theorem compact_diagonal (w : Lattice → ℝ) (hw : ∀ n, |w n| ≤ 1)
    (hdecay : ∀ δ > 0, ∃ s : Finset Lattice, ∀ n ∉ s, |w n| ≤ δ) :
    IsCompactOperator (diagonal w hw) := by
  apply (isClosed_setOf_isCompactOperator (σ₁₂ := RingHom.id ℂ)).closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s, h⟩ := hdecay (ε / 2) (by positivity)
  refine ⟨(truncate s).comp (diagonal w hw), (compact_truncate s).comp_clm _, ?_⟩
  rw [dist_eq_norm]
  exact (diagonal_tail_bound w hw s (by positivity) h).trans_lt (by linarith)

/-- The inverse Sobolev weight in the physical Fourier coordinates of the cell. -/
def sobolevWeight (a : ℝ) (k : Wave) (n : Lattice) : ℝ :=
  (Real.sqrt (1 + energy (wave a k n)))⁻¹

private theorem one_le_sqrt_energy (q : Wave) : 1 ≤ Real.sqrt (1 + energy q) := by
  simpa using Real.sqrt_le_sqrt (show 1 ≤ 1 + energy q by linarith [energy_nonneg q])

theorem sobolevWeight_bound (a : ℝ) (k : Wave) (n : Lattice) :
    |sobolevWeight a k n| ≤ 1 := by
  rw [sobolevWeight, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact inv_le_one_of_one_le₀ (one_le_sqrt_energy _)

theorem compact_sobolevWeight {a : ℝ} (ha : 0 < a) (k : Wave) :
    IsCompactOperator (diagonal (sobolevWeight a k) (sobolevWeight_bound a k)) := by
  apply compact_diagonal
  intro δ hδ
  let R := (δ⁻¹) ^ 2
  let hs := finite_energy_sublevel ha k R
  refine ⟨hs.toFinset, ?_⟩
  intro n hn
  have hR : R < energy (wave a k n) := by simpa using hn
  have hroot := Real.sqrt_le_sqrt (show δ⁻¹ ^ 2 ≤ 1 + energy (wave a k n) by linarith)
  rw [Real.sqrt_sq (inv_pos.mpr hδ).le] at hroot
  rw [sobolevWeight, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  simpa only [inv_inv] using (inv_le_inv₀ (by linarith [one_le_sqrt_energy (wave a k n)])
    (inv_pos.mpr hδ)).mpr hroot

/-- The transverse curl form graph in Fourier coordinates. -/
def TransverseCurl (a : ℝ) (k : Wave) (u c : CellL2) : Prop :=
  ∀ n, dot (wave a k n) (u n) = 0 ∧ curl (wave a k n) (u n) = c n

/-- A transverse field of finite curl energy is the image of an ℓ² sequence under the
inverse Sobolev weight. Its squared H¹ norm is exactly its curl graph norm squared. -/
theorem transverse_lift {a : ℝ} {k : Wave} {u c : CellL2} (hc : TransverseCurl a k u c) :
    ∃ v : CellL2, diagonal (sobolevWeight a k) (sobolevWeight_bound a k) v = u ∧
      ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖c‖ ^ 2 := by
  let b (n : Lattice) := Real.sqrt (1 + energy (wave a k n))
  let f (n : Lattice) : Polarization := (b n : ℂ) • u n
  have hsq (n : Lattice) : ‖f n‖ ^ 2 = ‖u n‖ ^ 2 + ‖c n‖ ^ 2 := by
    have he := transverse_energy (wave a k n) (u n) (hc n).1
    rw [(hc n).2] at he
    simp only [f, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [show b n ^ 2 = 1 + energy (wave a k n) from
      Real.sq_sqrt (by linarith [energy_nonneg (wave a k n)])]
    linarith
  have hsum : HasSum (fun n => ‖f n‖ ^ 2) (‖u‖ ^ 2 + ‖c‖ ^ 2) := by
    simpa only [hsq] using (hasSum_norm_sq u).add (hasSum_norm_sq c)
  let v : CellL2 := ⟨f, (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
    (by simpa using hsum.summable)⟩
  refine ⟨v, lp.ext (funext fun n => ?_), (hasSum_norm_sq v).unique hsum⟩
  change (sobolevWeight a k n : ℂ) • (b n : ℂ) • u n = u n
  have hb : b n ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_sqrt_energy _))
  rw [smul_smul, ← Complex.ofReal_mul, show sobolevWeight a k n * b n = 1 from inv_mul_cancel₀ hb]
  simp

/-- Compactness of the solenoidal cell form ball in the ℓ² norm. -/
theorem compact_closure_transverse_formBall {a : ℝ} (ha : 0 < a) (k : Wave)
    {R : ℝ} (hR : 0 ≤ R) : IsCompact (closure {u : CellL2 |
      ∃ c : CellL2, TransverseCurl a k u c ∧ ‖u‖ ^ 2 + ‖c‖ ^ 2 ≤ R ^ 2}) := by
  let S := diagonal (sobolevWeight a k) (sobolevWeight_bound a k)
  have hc := (compact_sobolevWeight ha k).isCompact_closure_image_closedBall
    (f := S.toLinearMap) R
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_mono
  rintro u ⟨c, hcurl, hbound⟩
  obtain ⟨v, hv, hnorm⟩ := transverse_lift hcurl
  exact ⟨v, by simpa using (sq_le_sq₀ (norm_nonneg _) hR).mp (hnorm.trans_le hbound), hv⟩

/-- An individual periodic-gauge plane wave with constant amplitude. -/
def mode (p : Wave) (u : Polarization) : Bloch.VectorField :=
  fun j x => Bloch.phase p x * u j

theorem covD_mode (p k : Wave) (u : Polarization) (i j : Axis) (x : Wave) :
    Bloch.covD k j (mode p u i) x =
      Bloch.phase p x * (Complex.I * ((p j + k j : ℝ) : ℂ) * u i) := by
  have hd := congrFun (Bloch.partialD_gauge p j (differentiable_const (u i))) x
  change Bloch.partialD j (Bloch.gauge p (fun _ => u i)) x +
    (Complex.I * (k j : ℂ)) * (Bloch.phase p x * u i) = _
  rw [hd]
  simp [Bloch.gauge, Bloch.covD, Bloch.partialD]
  ring

/-- The actual covariant curl of a single reciprocal-lattice plane wave has the
Fourier symbol used in the compactness proof. -/
theorem covCurl_mode (a : ℝ) (k : Wave) (n : Lattice) (u : Polarization) :
    Bloch.covCurl k (mode (wave a 0 n) u) =
      mode (wave a 0 n) (curl (wave a k n) u) := by
  funext i x
  fin_cases i <;> simp [Bloch.covCurl, Bloch.curlWith, covD_mode, mode, curl, wave]
    <;> ring

theorem covDiv_mode (a : ℝ) (k : Wave) (n : Lattice) (u : Polarization) (x : Wave) :
    Bloch.covDiv k (mode (wave a 0 n) u) x =
      Bloch.phase (wave a 0 n) x * (Complex.I * dot (wave a k n) u) := by
  simp [Bloch.covDiv, Bloch.divWith, Fin.sum_univ_three, covD_mode, dot, wave]
  ring

end Maxwell.Fiber
