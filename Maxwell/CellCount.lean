import Maxwell.FiberModes

/-! # Low Fourier mode counts for transverse cell fields -/

noncomputable section
namespace Maxwell.Fiber

open scoped BigOperators ComplexConjugate InnerProductSpace

/-- Lattice modes at or below the specified Fourier energy. -/
def lowModes {a : ℝ} (ha : 0 < a) (k : Wave) (R : ℝ) : Finset Lattice :=
  (finite_energy_sublevel ha k R).toFinset

@[simp] theorem mem_lowModes {a : ℝ} (ha : 0 < a) (k : Wave) (R : ℝ) (n : Lattice) :
    n ∈ lowModes ha k R ↔ energy (wave a k n) ≤ R :=
  Set.Finite.mem_toFinset _

private theorem cell_norm_sq_sum (u : CellL2) :
    HasSum (fun n => ‖u n‖ ^ 2) (‖u‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) u

private theorem eq_zero_of_lowModes_zero {a : ℝ} (ha : 0 < a) (k : Wave) {L R : ℝ}
    (hLR : L < R) {u c : CellL2} (hc : TransverseCurl a k u c)
    (henergy : ‖c‖ ^ 2 ≤ L * ‖u‖ ^ 2) (hzero : ∀ n ∈ lowModes ha k R, u n = 0) : u = 0 := by
  have hpoint (n : Lattice) : R * ‖u n‖ ^ 2 ≤ ‖c n‖ ^ 2 := by
    by_cases hn : n ∈ lowModes ha k R
    · simp [hzero n hn]
    · have hR := le_of_lt (lt_of_not_ge (by simpa only [mem_lowModes] using hn) :
          R < energy (wave a k n))
      rw [← (hc n).2, transverse_energy _ _ (hc n).1]
      exact mul_le_mul_of_nonneg_right hR (sq_nonneg _)
  have hsum := hasSum_le hpoint ((cell_norm_sq_sum u).mul_left R) (cell_norm_sq_sum c)
  by_contra hu
  have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  exact (not_lt_of_ge (hsum.trans henergy)) (mul_lt_mul_of_pos_right hLR hpos)

/-- A transverse curl energy bound makes restriction to the low modes injective.
Each retained mode contributes at most three complex coordinates. -/
theorem finrank_le_lowModes {a : ℝ} (ha : 0 < a) (k : Wave) (S : Submodule ℂ CellL2)
    {L R : ℝ} (hLR : L < R)
    (hS : ∀ u ∈ S, ∃ c, TransverseCurl a k u c ∧ ‖c‖ ^ 2 ≤ L * ‖u‖ ^ 2) :
    FiniteDimensional ℂ S ∧ Module.finrank ℂ S ≤ 3 * (lowModes ha k R).card := by
  let D := ↥(lowModes ha k R) × Axis
  let restrict : S →ₗ[ℂ] (D → ℂ) :=
    { toFun := fun u ni => u.val ni.1.val ni.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective restrict := by
    apply LinearMap.ker_eq_bot.mp
    apply (LinearMap.ker_eq_bot').2
    intro u hu
    obtain ⟨c, hc, henergy⟩ := hS u u.property
    apply Subtype.ext
    exact eq_zero_of_lowModes_zero ha k hLR hc henergy fun n hn => by
      apply PiLp.ext
      intro i
      exact congrFun hu (⟨n, hn⟩, i)
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  have hcard : Fintype.card D = 3 * (lowModes ha k R).card := by
    simp [D, Nat.mul_comm]
  rw [Module.finrank_fintype_fun_eq_card, hcard] at hdim
  exact ⟨FiniteDimensional.of_injective restrict hinj, hdim⟩

/-- The low-mode bound also bounds the size of every finite orthonormal family
lying in the energy-controlled transverse subspace. -/
theorem card_le_lowModes_of_orthonormal {a : ℝ} (ha : 0 < a) (k : Wave)
    (S : Submodule ℂ CellL2) {L R : ℝ} (hLR : L < R)
    (hS : ∀ u ∈ S, ∃ c, TransverseCurl a k u c ∧ ‖c‖ ^ 2 ≤ L * ‖u‖ ^ 2)
    {ι : Type*} [Fintype ι] (H : ι → CellL2)
    (hH : Orthonormal ℂ H) (hmem : ∀ i, H i ∈ S) :
    Fintype.card ι ≤ 3 * (lowModes ha k R).card := by
  obtain ⟨hfinite, hdim⟩ := finrank_le_lowModes ha k S hLR hS
  letI : FiniteDimensional ℂ S := hfinite
  let family (i : ι) : S := ⟨H i, hmem i⟩
  have hof : Orthonormal ℂ family := hH
  exact hof.linearIndependent.fintype_card_le_finrank.trans hdim

private theorem cellCurl_sum_smul {a : ℝ} {k : Wave} {ι : Type*} [Fintype ι]
    (b : ι → ℂ) (U V : ι → CellL2) (h : ∀ i, CellCurl a k (U i) (V i)) :
    CellCurl a k (∑ i, b i • U i) (∑ i, b i • V i) := by
  intro n
  change curlL (wave a k n) (modeL n (∑ i, b i • U i)) = modeL n (∑ i, b i • V i)
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (b i • ·) (h i n)

set_option maxHeartbeats 1000000 in
/-- A finite family of physical Maxwell cell solutions with orthonormal
magnetic fields and positive energies at most `Z` obeys the low-mode bound.
The magnetic span inherits its energy estimate from the electric coefficient
form and the Green identity on the full curl graph. -/
theorem card_le_lowModes_of_cell_eigenpairs {a : ℝ} (ha : 0 < a) (k : Wave)
    (A : CellL2 →L[ℂ] CellL2) {m Z R : ℝ}
    (hm : 0 < m) (hA : ∀ u, m * ‖u‖ ^ 2 ≤ (inner ℂ u (A u)).re)
    (hR : ‖A‖ ^ 2 / m * Z < R) {ι : Type*} [Fintype ι]
    (H E : ι → CellL2) (z : ι → ℝ) (hH : Orthonormal ℂ H)
    (hz : ∀ i, 0 < z i) (hZ : ∀ i, z i ≤ Z)
    (hcurlH : ∀ i, CellCurl a k (H i) (A (E i)))
    (hcurlE : ∀ i, CellCurl a k (E i) ((z i : ℂ) • H i)) :
    Fintype.card ι ≤ 3 * (lowModes ha k R).card := by
  classical
  let S := Submodule.span ℂ (Set.range H)
  have hmem (i : ι) : H i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have horth (i : ι) : H i ∈ (curlKernel a k)ᗮ := by
    have hzn : (z i : ℂ) ≠ 0 := by exact_mod_cast (hz i).ne'
    have hmemE : (z i : ℂ) • H i ∈ (curlKernel a k)ᗮ := (hcurlE i).range_orthogonal
    have h : (z i : ℂ)⁻¹ • ((z i : ℂ) • H i) ∈ (curlKernel a k)ᗮ :=
      Submodule.smul_mem (curlKernel a k)ᗮ (z i : ℂ)⁻¹ hmemE
    simpa only [inv_smul_smul₀ hzn] using h
  have hSorth : S ≤ (curlKernel a k)ᗮ :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr horth)
  refine card_le_lowModes_of_orthonormal ha k S hR ?_ H hH hmem
  intro u hu
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
  let e := ∑ i, b i • E i
  let u := ∑ i, b i • H i
  let t (i : ι) := b i * (z i : ℂ)
  have hc : CellCurl a k u (A e) := by
    simpa only [u, e, map_sum, map_smul] using cellCurl_sum_smul b H _ hcurlH
  have hd : CellCurl a k e (∑ i, t i • H i) := by
    simpa only [e, t, smul_smul] using cellCurl_sum_smul b E _ hcurlE
  refine ⟨A e, fun n => ⟨dot_eq_zero_of_mem_curlKernel_orthogonal (hSorth hu) n, hc n⟩, ?_⟩
  have hw : (inner ℂ e (A e)).re ≤ Z * ‖u‖ ^ 2 := by
    rw [← hd.green hc, show inner ℂ (∑ i, t i • H i) u =
      ∑ i, conj (t i) * b i from hH.inner_sum t b Finset.univ]
    have huSq : ‖u‖ ^ 2 = ∑ i, ‖b i‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      change (inner ℂ (∑ i, b i • H i) (∑ i, b i • H i)).re = _
      rw [hH.inner_sum b b Finset.univ, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]
    rw [huSq, Finset.mul_sum, Complex.re_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [show conj (t i) * b i = ((z i * Complex.normSq (b i) : ℝ) : ℂ) by
      simp only [t, map_mul, Complex.conj_ofReal, Complex.ofReal_mul,
        Complex.normSq_eq_conj_mul_self]
      ring, Complex.ofReal_re, ← Complex.sq_norm]
    exact mul_le_mul_of_nonneg_right (hZ i) (sq_nonneg _)
  have he : ‖e‖ ^ 2 ≤ Z * ‖u‖ ^ 2 / m :=
    (le_div_iff₀ hm).mpr (by simpa only [mul_comm _ m] using (hA e).trans hw)
  calc
    ‖A e‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖e‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm e) 2
    _ ≤ ‖A‖ ^ 2 * (Z * ‖u‖ ^ 2 / m) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = (‖A‖ ^ 2 / m * Z) * ‖u‖ ^ 2 := by ring

end Maxwell.Fiber
