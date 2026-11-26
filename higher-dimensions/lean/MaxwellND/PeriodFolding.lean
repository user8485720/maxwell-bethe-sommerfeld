import MaxwellND.Collar

/-! First-order residue folding of the periodic Maxwell graphs. -/

noncomputable section
namespace MaxwellND.Cell

open scoped ENNReal

variable {d : ℕ}

/-- The residue of an integer Fourier index modulo a positive scale. -/
abbrev CellResidue (d N : ℕ) := Fin d → Fin N

/-- Insert a subcell Fourier index in the specified parent-cell residue class. -/
def foldedIndex (N : ℕ) (r : CellResidue d N) (n : (Lattice d)) : (Lattice d) :=
  fun i => (N : ℤ) * n i + (r i : ℕ)

private theorem foldedIndex_injective {N : ℕ} (hN : 0 < N) (r : CellResidue d N) :
    Function.Injective (foldedIndex N r) := by
  intro n m h
  funext i
  have he := congrFun h i
  change (N : ℤ) * n i + (r i : ℕ) = (N : ℤ) * m i + (r i : ℕ) at he
  exact mul_left_cancel₀ (by exact_mod_cast hN.ne') (add_right_cancel he)

/-- Componentwise Euclidean division gives all parent-cell indices exactly once. -/
def foldedIndexEquiv {N : ℕ} (hN : 0 < N) : CellResidue d N × (Lattice d) ≃ (Lattice d) where
  toFun p := foldedIndex N p.1 p.2
  invFun n := (fun i => ⟨(n i % (N : ℤ)).toNat, by
    have hN' : 0 < (N : ℤ) := by exact_mod_cast hN
    exact (Int.toNat_lt (Int.emod_nonneg _ hN'.ne')).2 (Int.emod_lt_of_pos _ hN')⟩, fun i => n i / (N : ℤ))
  left_inv := by
    rintro ⟨r, n⟩
    have hN' : 0 < (N : ℤ) := by exact_mod_cast hN
    have hmod (i : Fin d) : foldedIndex N r n i % (N : ℤ) = (r i : ℕ) := by
      dsimp [foldedIndex]
      rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity)]
      exact_mod_cast (r i).isLt
    refine Prod.ext (funext fun i => Fin.ext (by simp [hmod])) (funext fun i => ?_)
    have h := Int.mul_ediv_add_emod (foldedIndex N r n i) (N : ℤ)
    rw [hmod] at h
    exact mul_left_cancel₀ hN'.ne' (add_right_cancel h)
  right_inv := by
    intro n
    funext i
    dsimp [foldedIndex]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hN.ne'))]
    exact Int.mul_ediv_add_emod _ _

section FormDegree
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

omit [NormedSpace ℂ H] in
private theorem cellNormSq_sum (u : (lp (fun _ : Lattice d => H) 2)) : HasSum (fun n => ‖u n‖ ^ 2) (‖u‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) u

/-- Restrict a parent-cell Fourier vector to one residue class and use subcell coordinates. -/
def restrictFoldedCell {N : ℕ} (hN : 0 < N) (r : CellResidue d N) : (lp (fun _ : Lattice d => H) 2) →ₗ[ℂ] (lp (fun _ : Lattice d => H) 2) where
  toFun u := ⟨fun n => u (foldedIndex N r n), by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (cellNormSq_sum u).summable.comp_injective (foldedIndex_injective hN r)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem restrictFoldedCell_apply {N : ℕ} (hN : 0 < N) (r : CellResidue d N)
    (u : (lp (fun _ : Lattice d => H) 2)) (n : (Lattice d)) : restrictFoldedCell hN r u n = u (foldedIndex N r n) := rfl

/-- Parseval for the orthogonal splitting into the Nᵈ residue classes. -/
theorem norm_sq_eq_sum_restrictFoldedCell {N : ℕ} (hN : 0 < N) (u : (lp (fun _ : Lattice d => H) 2)) :
    ‖u‖ ^ 2 = ∑ r : CellResidue d N, ‖restrictFoldedCell hN r u‖ ^ 2 := by
  classical
  let e := foldedIndexEquiv (d := d) hN
  let f (p : CellResidue d N × (Lattice d)) := ‖u (e p)‖ ^ 2
  have hf : Summable f := (cellNormSq_sum u).summable.comp_injective e.injective
  calc
    ‖u‖ ^ 2 = ∑' n : (Lattice d), ‖u n‖ ^ 2 := (cellNormSq_sum u).tsum_eq.symm
    _ = ∑' p, f p := (e.tsum_eq _).symm
    _ = ∑' r : CellResidue d N, ∑' n : (Lattice d), f (r, n) := hf.tsum_prod
    _ = ∑ r : CellResidue d N, ‖restrictFoldedCell hN r u‖ ^ 2 := by
      rw [tsum_fintype]
      exact Finset.sum_congr rfl fun r _ => (cellNormSq_sum (restrictFoldedCell hN r u)).tsum_eq

end FormDegree

/-- Subcell momentum in the coordinates obtained by dilating space by N. -/
def foldedMomentum (N : ℕ) (k : Symbol.Wavevector d) (r : CellResidue d N) : Symbol.Wavevector d :=
  fun i => (k i + (2 * Real.pi) * (r i : ℕ)) / (N : ℝ)

theorem wave_foldedIndex {N : ℕ} (hN : 0 < N) (k : Symbol.Wavevector d)
    (r : CellResidue d N) (n : (Lattice d)) :
    wave k (foldedIndex N r n) = (N : ℝ) • wave (foldedMomentum N k r) n := by
  have hNz : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  funext i
  simp only [wave, foldedIndex, foldedMomentum, Pi.smul_apply, smul_eq_mul, Int.cast_add,
    Int.cast_mul, Int.cast_natCast]
  field_simp
  ring


/-- The usual positive reciprocal box is preserved by every residue map. -/
theorem foldedMomentum_mem_box {N : ℕ} (hN : 0 < N) {k : Symbol.Wavevector d}
    (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 2 * Real.pi) (r : CellResidue d N) :
    ∀ i, 0 ≤ foldedMomentum N k r i ∧ foldedMomentum N k r i ≤ 2 * Real.pi := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have ha : 0 < 2 * Real.pi := by positivity
  intro i
  refine ⟨div_nonneg (add_nonneg (hk i).1 (by positivity)) hN'.le, ?_⟩
  apply (div_le_iff₀ hN').mpr
  have hr : (r i : ℕ) + 1 ≤ N := (r i).isLt
  have hr' : ((r i : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hr
  nlinarith [mul_le_mul_of_nonneg_left hr' ha.le, (hk i).2]

private theorem exteriorMode_real_scale (t : ℝ) (q : Symbol.Wavevector d)
    (u : ElectricMode d) :
    exteriorMode (t • q) u = (t : ℂ) • exteriorMode q u := by
  apply PiLp.ext
  rintro ⟨i,j⟩
  change Complex.I * (((t * q i : ℝ) : ℂ) * u j - ((t * q j : ℝ) : ℂ) * u i) =
    (t : ℂ) * (Complex.I * ((q i : ℂ) * u j - (q j : ℂ) * u i))
  push_cast
  ring

private theorem codifferentialMode_real_scale (t : ℝ) (q : Symbol.Wavevector d)
    (u : MagneticMode d) :
    codifferentialMode (t • q) u = (t : ℂ) • codifferentialMode q u := by
  apply PiLp.ext
  intro j
  change -Complex.I * (∑ i, ((t * q i : ℝ) : ℂ) * u (i,j)) =
    (t : ℂ) * (-Complex.I * ∑ i, (q i : ℂ) * u (i,j))
  simp only [Complex.ofReal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The parent exterior graph restricts to the subcell graph after dividing its derivative by N. -/
theorem Exterior.restrictFoldedCell {N : ℕ} (hN : 0 < N) (r : CellResidue d N)
    {k : Symbol.Wavevector d} {E : Electric d} {C : Magnetic d} (h : Exterior k E C) :
    Exterior (foldedMomentum N k r) (restrictFoldedCell hN r E)
      ((N : ℂ)⁻¹ • restrictFoldedCell hN r C) := by
  intro n
  have hn := h (foldedIndex N r n)
  rw [wave_foldedIndex hN, exteriorMode_real_scale, Complex.ofReal_natCast] at hn
  have hNz : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  change exteriorMode _ (E (foldedIndex N r n)) = (N : ℂ)⁻¹ • C (foldedIndex N r n)
  rw [← hn, smul_smul, inv_mul_cancel₀ hNz, one_smul]

/-- The codifferential carries the same factor as the exterior derivative. -/
theorem Codifferential.restrictFoldedCell {N : ℕ} (hN : 0 < N) (r : CellResidue d N)
    {k : Symbol.Wavevector d} {B : Magnetic d} {D : Electric d} (h : Codifferential k B D) :
    Codifferential (foldedMomentum N k r) (restrictFoldedCell hN r B)
      ((N : ℂ)⁻¹ • restrictFoldedCell hN r D) := by
  intro n
  have hn := h (foldedIndex N r n)
  rw [wave_foldedIndex hN, codifferentialMode_real_scale, Complex.ofReal_natCast] at hn
  have hNz : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  change codifferentialMode _ (B (foldedIndex N r n)) = (N : ℂ)⁻¹ • D (foldedIndex N r n)
  rw [← hn, smul_smul, inv_mul_cancel₀ hNz, one_smul]

private theorem pair_square_le {C a b x y : ℝ} (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : a + b ≤ C * (x + y)) : a ^ 2 + b ^ 2 ≤ 2 * C ^ 2 * (x ^ 2 + y ^ 2) := by
  have hs := (sq_le_sq₀ (add_nonneg ha hb) (mul_nonneg hC (add_nonneg hx hy))).2 h
  have hxy : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  nlinarith only [hs, mul_nonneg ha hb, mul_le_mul_of_nonneg_left hxy (sq_nonneg C)]

/-- First-order localization gain after integer folding. The material identity
is required separately, so the result also applies to general operators whose
residue blocks are copies of the seed. -/
theorem seedEstimate_folded {N : ℕ} (hN : 0 < N) {k : Symbol.Wavevector d}
    (S S_N : Electric d →L[ℂ] Electric d) {ω K : ℝ} (hK : 0 ≤ K)
    (hfold : ∀ (r : CellResidue d N) E,
      restrictFoldedCell hN r (S_N E) = S (restrictFoldedCell hN r E))
    (hseed : ∀ r : CellResidue d N, SeedEstimate (foldedMomentum N k r) S ω K) :
    SeedEstimate k S_N ((N : ℝ) * ω) (2*K / (N : ℝ)) := by
  intro B E C D hAlt he hd
  have hNz : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  let X := (N : ℂ)⁻¹ • (C - (((N : ℝ) * ω : ℝ) : ℂ) • B)
  let Y := (N : ℂ)⁻¹ • (D - (((N : ℝ) * ω : ℝ) : ℂ) • S_N E)
  have hm (r : CellResidue d N) :
      ‖restrictFoldedCell hN r B‖ + ‖restrictFoldedCell hN r E‖ ≤
        K * (‖restrictFoldedCell hN r X‖ + ‖restrictFoldedCell hN r Y‖) := by
    let Rb := restrictFoldedCell (H := MagneticMode d) hN r
    let Re := restrictFoldedCell (H := ElectricMode d) hN r
    have hX : Rb X = (N : ℂ)⁻¹ • Rb C - (ω : ℂ) • Rb B := by
      dsimp only [X]
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, smul_sub, smul_smul,
        ← mul_assoc, inv_mul_cancel₀ hNz, one_mul, map_sub, map_smul, map_smul]
    have hY : Re Y = (N : ℂ)⁻¹ • Re D - (ω : ℂ) • S (Re E) := by
      dsimp only [Y]
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, smul_sub, smul_smul,
        ← mul_assoc, inv_mul_cancel₀ hNz, one_mul, map_sub, map_smul, map_smul,
        show Re (S_N E) = S (Re E) from hfold r E]
    change ‖Rb B‖ + ‖Re E‖ ≤ K * (‖Rb X‖ + ‖Re Y‖)
    rw [hX, hY]
    exact hseed r _ _ _ _ (fun m => hAlt (foldedIndex N r m))
      (he.restrictFoldedCell hN r) (hd.restrictFoldedCell hN r)
  have hs : ‖B‖ ^ 2 + ‖E‖ ^ 2 ≤ 2 * K ^ 2 * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by
    rw [norm_sq_eq_sum_restrictFoldedCell hN B, norm_sq_eq_sum_restrictFoldedCell hN E,
      norm_sq_eq_sum_restrictFoldedCell hN X, norm_sq_eq_sum_restrictFoldedCell hN Y,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ =>
      pair_square_le hK (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hm r)
  have hwhole : ‖B‖ + ‖E‖ ≤ (2 * K) * (‖X‖ + ‖Y‖) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hh : (‖B‖ + ‖E‖) ^ 2 ≤ 2 * (‖B‖ ^ 2 + ‖E‖ ^ 2) := by
      nlinarith [sq_nonneg (‖B‖ - ‖E‖)]
    have hx : ‖X‖ ^ 2 + ‖Y‖ ^ 2 ≤ (‖X‖ + ‖Y‖) ^ 2 := by
      nlinarith [mul_nonneg (norm_nonneg X) (norm_nonneg Y)]
    nlinarith only [hh, hs, mul_le_mul_of_nonneg_left hx (sq_nonneg K)]
  have hNreal : ‖(N : ℂ)‖ = (N : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_natCast]
  dsimp only [X, Y] at hwhole
  simpa only [norm_smul, norm_inv, hNreal, ← mul_add, ← mul_assoc, ← div_eq_mul_inv]
    using hwhole

end MaxwellND.Cell
