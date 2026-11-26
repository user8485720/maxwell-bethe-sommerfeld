import Maxwell.CellCount
import Maxwell.CellModes

/-! # Counting distinct positive Maxwell cell frequencies -/

noncomputable section
namespace Maxwell.Fiber

open Set
open scoped InnerProductSpace ComplexConjugate

/-- Positive real cell energies through `Z` that admit nonzero Maxwell pairs. -/
def positiveCellEnergies (a : ℝ) (k : Wave) (A : CellL2 →L[ℂ] CellL2) (Z : ℝ) : Set ℝ :=
  {z | z ∈ Ioc 0 Z ∧ ¬ NoCellMode a k A (z : ℂ)}

private theorem exists_pair_of_mem_positiveCellEnergies {a : ℝ} {k : Wave}
    {A : CellL2 →L[ℂ] CellL2} {m z Z : ℝ} (hm : 0 < m)
    (hA : ∀ u, m * ‖u‖ ^ 2 ≤ (inner ℂ u (A u)).re)
    (hz : z ∈ positiveCellEnergies a k A Z) :
    ∃ H E : CellL2, CellCurl a k H (A E) ∧ CellCurl a k E ((z : ℂ) • H) ∧ H ≠ 0 := by
  by_contra hbad
  apply hz.2
  intro H E hH hE
  have h0 : H = 0 := by
    by_contra hne
    exact hbad ⟨H, E, hH, hE, hne⟩
  refine ⟨h0, ?_⟩
  have hAE : A E = 0 := by
    apply lp.ext
    funext n
    have he := hH n
    rw [h0] at he
    change curlL (wave a k n) 0 = (A E) n at he
    rw [map_zero] at he
    exact he.symm
  by_contra hEn
  have h := hA E
  rw [hAE, inner_zero_right, Complex.zero_re] at h
  exact (not_lt_of_ge h) (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hEn)))

private theorem magnetic_inner_eq_zero_of_energy_ne {a : ℝ} {k : Wave}
    {A : CellL2 →L[ℂ] CellL2} (hsym : (A : CellL2 →ₗ[ℂ] CellL2).IsSymmetric)
    {H E H' E' : CellL2} {z z' : ℝ} (hne : z ≠ z')
    (hH : CellCurl a k H (A E)) (hE : CellCurl a k E ((z : ℂ) • H))
    (hH' : CellCurl a k H' (A E')) (hE' : CellCurl a k E' ((z' : ℂ) • H')) :
    inner ℂ H H' = 0 := by
  have h := (hE.green hH').trans ((hsym E E').symm.trans (hH.green hE'))
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
  have hneC : (z : ℂ) ≠ (z' : ℂ) := by exact_mod_cast hne
  have hz : ((z : ℂ) - (z' : ℂ)) * inner ℂ H H' = 0 := by
    rw [sub_mul, h, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hneC)

set_option maxHeartbeats 1000000 in
/-- Every finite subset of the positive cell energies obeys the low-mode count. -/
theorem ncard_le_lowModes_of_finite_subset_positiveCellEnergies {a : ℝ} (ha : 0 < a) (k : Wave)
    (A : CellL2 →L[ℂ] CellL2) {m Z R : ℝ} (hm : 0 < m)
    (hA : ∀ u, m * ‖u‖ ^ 2 ≤ (inner ℂ u (A u)).re)
    (hsym : (A : CellL2 →ₗ[ℂ] CellL2).IsSymmetric)
    (hR : ‖A‖ ^ 2 / m * Z < R) {s : Set ℝ}
    (hs : s.Finite) (hsub : s ⊆ positiveCellEnergies a k A Z) :
    s.ncard ≤ 3 * (lowModes ha k R).card := by
  classical
  letI : Fintype s := hs.fintype
  choose H E hH hE hHne using fun i : s =>
    exists_pair_of_mem_positiveCellEnergies hm hA (hsub i.property)
  let r (i : s) : ℂ := (‖H i‖ : ℂ)⁻¹
  have ho : Orthonormal ℂ (fun i => r i • H i) := by
    constructor
    · intro i
      rw [norm_smul, show ‖r i‖ = ‖H i‖⁻¹ by simp [r]]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hHne i))
    · intro i j hij
      have hneq : (i : ℝ) ≠ (j : ℝ) := fun heq => hij (Subtype.ext heq)
      rw [inner_smul_left, inner_smul_right,
        magnetic_inner_eq_zero_of_energy_ne hsym hneq (hH i) (hE i) (hH j) (hE j)]
      simp
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine card_le_lowModes_of_cell_eigenpairs ha k A hm hA hR
    (fun i => r i • H i) (fun i => r i • E i) (fun i : s => (i : ℝ)) ho
    (fun i => (hsub i.property).1.1) (fun i => (hsub i.property).1.2) ?_ ?_
  · intro i
    simpa only [map_smul] using (hH i).smul (r i)
  · intro i
    simpa only [smul_comm (r i) ((i : ℝ) : ℂ)] using (hE i).smul (r i)

/-- For one cell fiber, the set of positive energies through `Z` is finite,
with cardinality bounded by three times the low Fourier mode count. -/
theorem finite_positiveCellEnergies_le_lowModes {a : ℝ} (ha : 0 < a) (k : Wave)
    (A : CellL2 →L[ℂ] CellL2) {m Z R : ℝ} (hm : 0 < m)
    (hA : ∀ u, m * ‖u‖ ^ 2 ≤ (inner ℂ u (A u)).re)
    (hsym : (A : CellL2 →ₗ[ℂ] CellL2).IsSymmetric) (hR : ‖A‖ ^ 2 / m * Z < R) :
    (positiveCellEnergies a k A Z).Finite ∧
      (positiveCellEnergies a k A Z).ncard ≤ 3 * (lowModes ha k R).card := by
  have hfin : (positiveCellEnergies a k A Z).Finite := by
    by_contra hinf
    obtain ⟨s, hsub, hs, hsCard⟩ :=
      (show (positiveCellEnergies a k A Z).Infinite from hinf).exists_subset_ncard_eq
        (3 * (lowModes ha k R).card + 1)
    have hb := ncard_le_lowModes_of_finite_subset_positiveCellEnergies ha k A hm hA hsym hR hs hsub
    omega
  exact ⟨hfin, ncard_le_lowModes_of_finite_subset_positiveCellEnergies ha k A hm hA hsym hR
    hfin (Subset.refl _)⟩

/-- Squaring identifies positive frequencies through `W` with the counted
positive energies through `W²`, preserving the same finite cardinality. -/
theorem finite_positiveCellFrequencies_le_lowModes {a : ℝ} (ha : 0 < a) (k : Wave)
    (A : CellL2 →L[ℂ] CellL2) {m W R : ℝ} (hm : 0 < m) (hW : 0 ≤ W)
    (hA : ∀ u, m * ‖u‖ ^ 2 ≤ (inner ℂ u (A u)).re)
    (hsym : (A : CellL2 →ₗ[ℂ] CellL2).IsSymmetric) (hR : ‖A‖ ^ 2 / m * W ^ 2 < R) :
    {ω : ℝ | ω ∈ Ioc 0 W ∧ ¬ NoCellMode a k A ((ω ^ 2 : ℝ) : ℂ)}.Finite ∧
      {ω : ℝ | ω ∈ Ioc 0 W ∧ ¬ NoCellMode a k A ((ω ^ 2 : ℝ) : ℂ)}.ncard ≤
        3 * (lowModes ha k R).card := by
  let s : Set ℝ := positiveCellEnergies a k A (W ^ 2)
  let t : Set ℝ := {ω | ω ∈ Ioc 0 W ∧ ¬ NoCellMode a k A ((ω ^ 2 : ℝ) : ℂ)}
  obtain ⟨hs, hb⟩ := finite_positiveCellEnergies_le_lowModes ha k A hm hA hsym hR
  have himg : Real.sqrt '' s = t := by
    ext ω
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨⟨hz₀, hzW⟩, hmode⟩ := hz
      have hsq := Real.sq_sqrt hz₀.le
      exact ⟨⟨Real.sqrt_pos.2 hz₀, (sq_le_sq₀ (Real.sqrt_nonneg _) hW).mp (hsq.trans_le hzW)⟩,
        hsq.symm ▸ hmode⟩
    · rintro ⟨⟨hω, hωW⟩, hmode⟩
      exact ⟨ω ^ 2, ⟨⟨sq_pos_of_pos hω, pow_le_pow_left₀ hω.le hωW 2⟩, hmode⟩,
        Real.sqrt_sq hω.le⟩
  have hinj : Set.InjOn Real.sqrt s := by
    intro x hx y hy he
    have hx₀ : 0 ≤ x := hx.1.1.le
    have hy₀ : 0 ≤ y := hy.1.1.le
    rw [← Real.sq_sqrt hx₀, ← Real.sq_sqrt hy₀, he]
  change t.Finite ∧ t.ncard ≤ _
  rw [← himg, Set.ncard_image_of_injOn hinj]
  exact ⟨hs.image _, hb⟩

/-- At zero quasimomentum the low modes fit in the integer coordinate cube
with radius `ceil (sqrt R / a)`. -/
theorem card_lowModes_zero_le_cube {a : ℝ} (ha : 0 < a) (R : ℝ) :
    (lowModes ha 0 R).card ≤ (2 * (⌈Real.sqrt R / a⌉ : ℤ).toNat + 1) ^ 3 := by
  let N : ℤ := ⌈Real.sqrt R / a⌉
  let box := Fintype.piFinset fun _ : Axis => Finset.Icc (-N) N
  have hN : 0 ≤ N := Int.ceil_nonneg (div_nonneg (Real.sqrt_nonneg _) ha.le)
  have hsub : lowModes ha 0 R ⊆ box := by
    intro n hn
    have henergy := (mem_lowModes ha 0 R n).mp hn
    have hR := (energy_nonneg (wave a 0 n)).trans henergy
    apply Fintype.mem_piFinset.2
    intro i
    have hterm : (wave a 0 n i) ^ 2 ≤ R :=
      (Finset.single_le_sum (f := fun j => (wave a 0 n j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans henergy
    have habs : |a * (n i : ℝ)| ≤ Real.sqrt R := by
      apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [sq_abs, Real.sq_sqrt hR]
      simpa [wave] using hterm
    have hb : |(n i : ℝ)| ≤ Real.sqrt R / a := by
      apply (le_div_iff₀ ha).mpr
      rwa [abs_mul, abs_of_pos ha, mul_comm] at habs
    have hbN : |(n i : ℝ)| ≤ (N : ℝ) := hb.trans (Int.le_ceil _)
    exact Finset.mem_Icc.mpr (abs_le.mp (show |n i| ≤ N by exact_mod_cast hbN))
  have hsize : (Finset.Icc (-N) N).card = 2 * N.toNat + 1 := by
    rw [Int.card_Icc]
    omega
  exact (Finset.card_le_card hsub).trans_eq (by
    dsimp [box]
    rw [Fintype.card_piFinset_const, hsize])

end Maxwell.Fiber
