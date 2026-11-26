import Maxwell.MinMax
import Maxwell.HillFiber
import Maxwell.CompactEigenlevels
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Min–max ordering of a diagonal Fourier form -/

noncomputable section
namespace Maxwell.MinMax

abbrev OrderedCoefficients := lp (fun _ : ℕ => ℂ) 2

private theorem ordered_sum_sq (u : OrderedCoefficients) :
    HasSum (fun n => ‖u n‖ ^ 2) (‖u‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) u

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

private def coordinatePlaneMap (e : ℕ → H) (k : ℕ) : (Fin (k + 1) → ℂ) →ₗ[ℂ] H where
  toFun c := ∑ i, c i • e i
  map_add' c d := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, RingHom.id_apply, ← Finset.smul_sum, smul_assoc]

private theorem coordinatePlaneMap_coeff (J : H →ₗ[ℂ] OrderedCoefficients) (e : ℕ → H)
    (he : ∀ n, J (e n) = lp.single 2 n (1 : ℂ)) (k : ℕ) (c : Fin (k + 1) → ℂ) (n : ℕ) :
    J (coordinatePlaneMap e k c) n = if hn : n < k + 1 then c ⟨n, hn⟩ else 0 := by
  classical
  change J (∑ i : Fin (k + 1), c i • e i) n = _
  simp only [map_sum, map_smul, he, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply]
  by_cases hn : n < k + 1
  · let i : Fin (k + 1) := ⟨n, hn⟩
    rw [dif_pos hn, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [i]
    · intro j _ hj
      have hnj : n ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      simp [Pi.single_eq_of_ne hnj]
  · rw [dif_neg hn]
    apply Finset.sum_eq_zero
    intro i _
    have hni : n ≠ (i : ℕ) := fun h => hn (h ▸ i.isLt)
    simp [Pi.single_eq_of_ne hni]

private theorem coordinatePlaneMap_injective (J : H →ₗ[ℂ] OrderedCoefficients) (e : ℕ → H)
    (he : ∀ n, J (e n) = lp.single 2 n (1 : ℂ)) (k : ℕ) :
    Function.Injective (coordinatePlaneMap e k) := by
  intro c d h
  funext i
  have hi := congrArg (fun u : H => J u (i : ℕ)) h
  simpa only [coordinatePlaneMap_coeff J e he k, dif_pos i.isLt] using hi

/-- The first coordinate vectors provide a trial plane of every finite dimension. -/
theorem nonempty_plane_of_single_coordinates (J : H →ₗ[ℂ] OrderedCoefficients)
    (e : ℕ → H) (he : ∀ n, J (e n) = lp.single 2 n (1 : ℂ)) (k : ℕ) :
    Nonempty (Plane H k) := by
  let L := coordinatePlaneMap e k
  exact ⟨{ space := L.range
           hasBasis := ⟨(Pi.basisFun ℂ (Fin (k + 1))).map
             (LinearEquiv.ofInjective L (coordinatePlaneMap_injective J e he k))⟩ }⟩

private theorem exists_unit_zero_before (J : H →ₗ[ℂ] OrderedCoefficients) {k : ℕ}
    (P : Plane H k) :
    ∃ u : P.Ray, ∀ n < k, J (P.vector u) n = 0 := by
  let restrict : P.space →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fun u i => J u.val i
      map_add' := fun _ _ => by ext; simp only [Submodule.coe_add, map_add, lp.coeFn_add, Pi.add_apply]
      map_smul' := fun _ _ => by ext; simp only [Submodule.coe_smul, map_smul, lp.coeFn_smul,
        Pi.smul_apply, RingHom.id_apply] }
  have hnoninj : ¬ Function.Injective restrict := by
    intro hinj
    have hh := LinearMap.finrank_le_finrank_of_injective hinj
    rw [P.finrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hh
    omega
  have hker : restrict.ker ≠ ⊥ := fun h => hnoninj (LinearMap.ker_eq_bot.mp h)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let c : ℂ := (‖v‖ : ℂ)⁻¹
  let w : P.space := c • v
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, show ‖c‖ = ‖v‖⁻¹ by simp [c], inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  refine ⟨⟨w, by simpa only [Metric.mem_sphere, dist_zero_right] using hw⟩, fun n hn => ?_⟩
  have hvn : J v.val n = 0 := congrFun (LinearMap.mem_ker.mp hv) (⟨n, hn⟩ : Fin k)
  change J ((c • v : P.space).val) n = 0
  rw [Submodule.coe_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, hvn, smul_zero]

/-- Ordered coefficient expansion determines the actual infimum of plane
suprema. The coefficient map can come from a Hilbert basis of a compact
resolvent, and the form domain carries its physical normalization norm. -/
theorem level_eq_of_ordered_diagonal (k : ℕ) (J : H →ₗ[ℂ] OrderedCoefficients)
    (hJ : ∀ u, ‖J u‖ = ‖u‖) (e : ℕ → H)
    (he : ∀ n, J (e n) = lp.single 2 n (1 : ℂ)) (levels : ℕ → ℝ) (hlevels : Monotone levels)
    (q : H → ℝ) (hq : ∀ u, HasSum (fun n => levels n * ‖J u n‖ ^ 2) (q u))
    (hAdm : Admissible k q) :
    level k q = levels k := by
  classical
  let L := coordinatePlaneMap e k
  let P : Plane H k :=
    { space := L.range
      hasBasis := ⟨(Pi.basisFun ℂ (Fin (k + 1))).map
        (LinearEquiv.ofInjective L (coordinatePlaneMap_injective J e he k))⟩ }
  letI : Nonempty (Plane H k) := ⟨P⟩
  have hnorm (u : H) (hu : ‖u‖ = 1) :
      HasSum (fun n => levels k * ‖J u n‖ ^ 2) (levels k) := by
    simpa only [hJ, hu, one_pow, mul_one] using (ordered_sum_sq (J u)).mul_left (levels k)
  apply le_antisymm
  · apply (ciInf_le hAdm.outer_bddBelow P).trans
    obtain ⟨w, _⟩ := exists_unit_zero_before J P
    letI : Nonempty P.Ray := ⟨w⟩
    apply ciSup_le
    intro u
    have hh : P.vector u ∈ L.range := u.val.property
    obtain ⟨c, hc⟩ := hh
    apply hasSum_le _ (hq (P.vector u)) (hnorm (P.vector u) (P.vector_norm u))
    intro n
    by_cases hn : n ≤ k
    · exact mul_le_mul_of_nonneg_right (hlevels hn) (sq_nonneg _)
    · rw [← hc, show J (L c) n = 0 from
        (coordinatePlaneMap_coeff J e he k c n).trans (dif_neg (by omega))]
      simp
  · apply le_ciInf
    intro Q
    obtain ⟨u, hu⟩ := exists_unit_zero_before J Q
    apply (hasSum_le _ (hnorm (Q.vector u) (Q.vector_norm u)) (hq (Q.vector u))).trans
      (le_ciSup (hAdm.above Q) u)
    intro n
    by_cases hn : n < k
    · simp [hu n hn]
    · exact mul_le_mul_of_nonneg_right (hlevels (le_of_not_gt hn)) (sq_nonneg _)

end Maxwell.MinMax

namespace Maxwell.Hill

open scoped InnerProductSpace ComplexConjugate BoundedContinuousFunction

theorem fourierRayleigh_admissible {a k s : ℝ} {W R : FourierL2 →L[ℂ] FourierL2}
    (hi : Function.Injective R)
    (hR : ∀ u f, ShiftedSchrodinger a k s W u f ↔ R f = u) (n : ℕ) :
    MinMax.Admissible n (fourierRayleigh R hi s) := by
  apply MinMax.admissible_of_continuousOn_planes
  · refine ⟨-‖W‖, fun u hu => ?_⟩
    simpa only [hu, one_pow, mul_one] using fourierRayleigh_lower hi hR u
  · intro P
    have hU : Continuous fun u : P.space => u.val.val :=
      continuous_subtype_val.comp continuous_subtype_val
    have hOp : Continuous fun u : P.space => schrodingerOperator R hi s u.val :=
      ((schrodingerOperator R hi s).comp P.space.subtype).continuous_of_finiteDimensional
    exact Complex.continuous_re.comp (hU.inner hOp)

/-- A decreasing positive eigenbasis for the compact shifted inverse gives
the actual ordered min–max values of the physical Rayleigh form on the maximal
Fourier operator domain. The ordering includes multiplicities. -/
theorem level_fourierRayleigh_eq {a k s : ℝ} {W R : FourierL2 →L[ℂ] FourierL2}
    (hi : Function.Injective R) (hSym : R.IsSymmetric)
    (hR : ∀ u f, ShiftedSchrodinger a k s W u f ↔ R f = u)
    (B : HilbertBasis ℕ ℂ FourierL2) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (hrAnti : Antitone r) (hEigen : ∀ n, R (B n) = (r n : ℂ) • B n) (j : ℕ) :
    MinMax.level j (fourierRayleigh R hi s) = (r j)⁻¹ - s := by
  let μ (n : ℕ) := (r n)⁻¹ - s
  have hμ : Monotone μ := fun i j hij =>
    sub_le_sub_right (inv_anti₀ (hr j) (hrAnti hij)) _
  have hrC (n : ℕ) : (r n : ℂ) ≠ 0 := by exact_mod_cast (hr n).ne'
  let J : ShiftedDomain R →ₗ[ℂ] MinMax.OrderedCoefficients :=
    B.repr.toLinearEquiv.toLinearMap.comp (ShiftedDomain R).subtype
  let e (n : ℕ) : ShiftedDomain R :=
    ⟨B n, ⟨((r n : ℂ)⁻¹) • B n, by
      change R (((r n : ℂ)⁻¹) • B n) = B n
      rw [map_smul, hEigen, inv_smul_smul₀ (hrC n)]⟩⟩
  have hJ (u : ShiftedDomain R) : ‖J u‖ = ‖u‖ := B.repr.norm_map u.val
  have he (n : ℕ) : J (e n) = lp.single 2 n (1 : ℂ) := B.repr_self n
  have hshift (u : ShiftedDomain R) (n : ℕ) :
      B.repr (shiftedOperator R hi u) n = (r n : ℂ)⁻¹ * B.repr u.val n := by
    have h := hSym (B n) (shiftedOperator R hi u)
    change inner ℂ (R (B n)) (shiftedOperator R hi u) =
      inner ℂ (B n) (R (shiftedOperator R hi u)) at h
    rw [hEigen, apply_shiftedOperator, inner_smul_left, Complex.conj_ofReal,
      ← B.repr_apply_apply, ← B.repr_apply_apply] at h
    rw [← h, ← mul_assoc, inv_mul_cancel₀ (hrC n), one_mul]
  have hdiag (u : ShiftedDomain R) (n : ℕ) :
      B.repr (schrodingerOperator R hi s u) n = (μ n : ℂ) * J u n := by
    change B.repr (shiftedOperator R hi u - (s : ℂ) • u.val) n = (μ n : ℂ) * B.repr u.val n
    simp only [map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
      hshift, μ, Complex.ofReal_sub, Complex.ofReal_inv, smul_eq_mul]
    ring
  refine MinMax.level_eq_of_ordered_diagonal j J hJ e he μ hμ _ ?_
    (fourierRayleigh_admissible hi hR j)
  intro u
  have hsum := Complex.reCLM.hasSum
    (B.hasSum_inner_mul_inner u.val (schrodingerOperator R hi s u))
  convert hsum using 1
  funext n
  change μ n * ‖J u n‖ ^ 2 = (inner ℂ u.val (B n) * inner ℂ (B n) (schrodingerOperator R hi s u)).re
  rw [← inner_conj_symm u.val (B n), ← B.repr_apply_apply, ← B.repr_apply_apply, hdiag]
  change _ = (conj (J u n) * ((μ n : ℂ) * J u n)).re
  rw [show conj (J u n) * ((μ n : ℂ) * J u n) =
    (μ n : ℂ) * (conj (J u n) * J u n) by ring,
    ← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.sq_norm]


private theorem fourierL2_infinite_dimensional : ¬ FiniteDimensional ℂ FourierL2 := by
  intro h
  letI : FiniteDimensional ℂ FourierL2 := h
  let d := Module.finrank ℂ FourierL2
  let m (i : Fin (d + 1)) : ℤ := (i : ℕ)
  have hm : Function.Injective m := by
    intro i j he
    change ((i.val : ℕ) : ℤ) = ((j.val : ℕ) : ℤ) at he
    exact Fin.ext (by exact_mod_cast he)
  let u (i : Fin (d + 1)) : FourierL2 := lp.single 2 (m i) 1
  have hu : Orthonormal ℂ u := by
    constructor
    · intro i
      simp only [u, lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]
    · intro i j hij
      change inner ℂ (lp.single 2 (m i) (1 : ℂ) : FourierL2) (lp.single 2 (m j) (1 : ℂ)) = 0
      rw [lp.inner_single_left, lp.single_apply_ne _ _ _ (hm.ne hij), inner_zero_right]
  have hi := hu.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin] at hi
  change d + 1 ≤ d at hi
  omega

/-- The concrete physical-period Schrödinger operator has ordered variational
levels on its maximal Fourier domain. The associated eigenvectors form a
Hilbert basis, and the levels include their multiplicities. -/
theorem exists_physical_ordered_levels {P : ℝ} [Fact (0 < P)] (k : ℝ)
    (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) {s : ℝ}
    (hs : ‖fourierPotential (descendPotential V hV)‖ < s) :
    ∃ (R : FourierL2 →L[ℂ] FourierL2) (hi : Function.Injective R)
      (levels : ℕ → ℝ) (B : HilbertBasis ℕ ℂ FourierL2),
      IsCompactOperator R ∧ R.IsPositive ∧
      (∀ u f, ShiftedSchrodinger (2 * Real.pi / P) k s
        (fourierPotential (descendPotential V hV)) u f ↔ R f = u) ∧
      Monotone levels ∧ ∀ n, MinMax.level n (fourierRayleigh R hi s) = levels n ∧
        FourierEigen (2 * Real.pi / P) k (fourierPotential (descendPotential V hV)) (levels n) (B n) := by
  obtain ⟨R, hc, hp, hi, hR⟩ := exists_physical_shifted_inverse k V hV hs
  obtain ⟨r, B, hr, ha, _, hEig, _⟩ :=
    Maxwell.exists_ordered_compact_eigenbasis R hc hp hi fourierL2_infinite_dimensional
  refine ⟨R, hi, fun n => (r n)⁻¹ - s, B, hc, hp, hR, ?_, fun n => ⟨?_, ?_⟩⟩
  · intro i j hij
    exact sub_le_sub_right (inv_anti₀ (hr j) (ha hij)) _
  · exact level_fourierRayleigh_eq hi hp.isSymmetric hR B r hr ha hEig n
  · have hn : (r n)⁻¹ - s + s ≠ 0 := by
      rw [sub_add_cancel]
      exact inv_ne_zero (hr n).ne'
    apply (fourierEigen_iff_inverse_eigen hR hn (B n)).2
    rw [sub_add_cancel, Complex.ofReal_inv, inv_inv, hEig]


private theorem schrodingerOperator_mode {a k s : ℝ} {W R : FourierL2 →L[ℂ] FourierL2}
    (hi : Function.Injective R) (hR : ∀ u f, ShiftedSchrodinger a k s W u f ↔ R f = u)
    (u : ShiftedDomain R) (n : ℤ) :
    schrodingerOperator R hi s u n = (modeEnergy a k n : ℂ) * u.val n + W u.val n := by
  have he := (hR _ _ |>.mpr (apply_shiftedOperator R hi u)) n
  change ((s + modeEnergy a k n : ℝ) : ℂ) * u.val n + W u.val n =
    shiftedOperator R hi u n at he
  change shiftedOperator R hi u n - (s : ℂ) * u.val n = _
  rw [← he, Complex.ofReal_add]
  ring

theorem mem_shiftedDomain_iff_kinetic {a k s : ℝ} {W R : FourierL2 →L[ℂ] FourierL2}
    (hR : ∀ u f, ShiftedSchrodinger a k s W u f ↔ R f = u) (u : FourierL2) :
    u ∈ ShiftedDomain R ↔ Memℓp (fun n => (modeEnergy a k n : ℂ) * u n) 2 := by
  constructor
  · rintro ⟨f, hf⟩
    have h := (hR u f).mpr hf
    let g := f - W u - (s : ℂ) • u
    have hg (n : ℤ) : g n = (modeEnergy a k n : ℂ) * u n := by
      change f n - W u n - (s : ℂ) * u n = _
      rw [← h n, Complex.ofReal_add]
      ring
    have hg' : Memℓp (fun n => g n) 2 := g.property
    simpa only [hg] using hg'
  · intro h
    let g : FourierL2 := ⟨_, h⟩
    let f := g + W u + (s : ℂ) • u
    refine ⟨f, (hR u f).mp fun n => ?_⟩
    change ((s + modeEnergy a k n : ℝ) : ℂ) * u n + W u n =
      (modeEnergy a k n : ℂ) * u n + W u n + (s : ℂ) * u n
    rw [Complex.ofReal_add]
    ring

private theorem memℓp_kinetic_shift {a k l : ℝ} {u : FourierL2}
    (h : Memℓp (fun n => (modeEnergy a k n : ℂ) * u n) 2) :
    Memℓp (fun n => (modeEnergy a l n : ℂ) * u n) 2 := by
  let g : FourierL2 := ⟨_, h⟩
  let v : FourierL2 := (2 : ℂ) • g + ((2 * (l - k)^2 : ℝ) : ℂ) • u
  apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hs : Summable fun n => ‖v n‖ ^ 2 := by
    simpa using (lp.hasSum_norm (p := 2) (by norm_num) v).summable
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hs
  intro n
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hv : v n = ((2 * modeEnergy a k n + 2 * (l-k)^2 : ℝ) : ℂ) * u n := by
    change (2 : ℂ) * ((modeEnergy a k n : ℂ) * u n) + ((2 * (l-k)^2 : ℝ) : ℂ) * u n = _
    push_cast
    ring
  have hL : 0 ≤ modeEnergy a l n := sq_nonneg _
  have hK : 0 ≤ 2 * modeEnergy a k n + 2 * (l-k)^2 := by unfold modeEnergy; positivity
  rw [hv, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hL, Real.norm_of_nonneg hK]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold modeEnergy
  nlinarith [sq_nonneg (a * (n : ℝ) + k - (l - k))]

/-- The maximal Fourier domain is independent of the Bloch momentum. -/
theorem shiftedDomain_eq_of_momentum {a k l s : ℝ} {W R S : FourierL2 →L[ℂ] FourierL2}
    (hR : ∀ u f, ShiftedSchrodinger a k s W u f ↔ R f = u)
    (hS : ∀ u f, ShiftedSchrodinger a l s W u f ↔ S f = u) :
    ShiftedDomain R = ShiftedDomain S := by
  ext u
  rw [mem_shiftedDomain_iff_kinetic hR, mem_shiftedDomain_iff_kinetic hS]
  exact ⟨memℓp_kinetic_shift, memℓp_kinetic_shift⟩

theorem kineticRayleigh_hasSum {a k s : ℝ} {W R : FourierL2 →L[ℂ] FourierL2}
    (hi : Function.Injective R) (hR : ∀ u f, ShiftedSchrodinger a k s W u f ↔ R f = u)
    (u : ShiftedDomain R) :
    HasSum (fun n => modeEnergy a k n * ‖u.val n‖^2)
      (fourierRayleigh R hi s u - (inner ℂ u.val (W u.val)).re) := by
  let f := schrodingerOperator R hi s u - W u.val
  have hs := Complex.reCLM.hasSum (lp.hasSum_inner u.val f)
  have hf (n : ℤ) : f n = (modeEnergy a k n : ℂ) • u.val n := by
    change schrodingerOperator R hi s u n - W u.val n = _
    rw [schrodingerOperator_mode hi hR, add_sub_cancel_right, smul_eq_mul]
  change HasSum (fun n => (inner ℂ (u.val n) (f n)).re) (inner ℂ u.val f).re at hs
  have hnorm (n : ℤ) : (inner ℂ (u.val n) (u.val n)).re = ‖u.val n‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (u.val n)
  simp only [hf, inner_smul_right, Complex.re_ofReal_mul, hnorm] at hs
  simpa only [f, inner_sub_right, Complex.sub_re, fourierRayleigh] using hs

private theorem modeEnergy_abs_sub_le (a k l : ℝ) (n : ℤ) :
    |modeEnergy a l n - modeEnergy a k n| ≤
      |l - k| * (modeEnergy a k n + 1 + |l - k|) := by
  let b := a * (n : ℝ) + k
  let δ := l - k
  have he : modeEnergy a l n - modeEnergy a k n = 2 * δ * b + δ^2 := by
    unfold modeEnergy
    dsimp only [b, δ]
    ring
  have hb : 2 * |b| ≤ b^2 + 1 := by nlinarith [sq_nonneg (|b| - 1), sq_abs b]
  rw [he]
  calc
    _ ≤ |2 * δ * b| + |δ^2| := abs_add_le _ _
    _ = |δ| * (2 * |b|) + |δ|^2 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    _ ≤ |δ| * (b^2 + 1) + |δ|^2 :=
      add_le_add_left (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) _
    _ = _ := by
      change |δ| * (b^2 + 1) + |δ|^2 = |δ| * (b^2 + 1 + |δ|)
      ring

private theorem fourierRayleigh_abs_sub_le {a k l s : ℝ} {W R S : FourierL2 →L[ℂ] FourierL2}
    (hi : Function.Injective R) (hj : Function.Injective S)
    (hR : ∀ u f, ShiftedSchrodinger a k s W u f ↔ R f = u)
    (hS : ∀ u f, ShiftedSchrodinger a l s W u f ↔ S f = u)
    (u : ShiftedDomain R) (v : ShiftedDomain S) (he : v.val = u.val) (hu : ‖u‖ = 1) :
    |fourierRayleigh S hj s v - fourierRayleigh R hi s u| ≤
      |l - k| * (fourierRayleigh R hi s u + ‖W‖ + 1 + |l - k|) := by
  let q := fourierRayleigh R hi s u
  let p := fourierRayleigh S hj s v
  let d := |l - k|
  let C := (inner ℂ u.val (W u.val)).re
  have hk : HasSum (fun n => modeEnergy a k n * ‖u.val n‖^2) (q - C) :=
    kineticRayleigh_hasSum hi hR u
  have hl : HasSum (fun n => modeEnergy a l n * ‖u.val n‖^2) (p - C) := by
    simpa only [he] using kineticRayleigh_hasSum hj hS v
  have hs : HasSum (fun n => (modeEnergy a l n - modeEnergy a k n) * ‖u.val n‖^2) (p - q) := by
    simpa only [sub_mul, sub_sub_sub_cancel_right] using hl.sub hk
  have hn : HasSum (fun n => ‖u.val n‖^2) 1 := by
    have hu' : ‖u.val‖ = 1 := hu
    simpa [hu'] using lp.hasSum_norm (p := 2) (by norm_num) u.val
  have hB : HasSum (fun n => d * (modeEnergy a k n + 1 + d) * ‖u.val n‖^2)
      (d * (q - C + 1 + d)) := by
    have h := (hk.add (hn.mul_left (1 + d))).mul_left d
    convert h using 1
    · funext n
      ring
    · ring
  have hC : -‖W‖ ≤ C := by
    have h := (Complex.re_le_norm (-(inner ℂ u.val (W u.val)))).trans_eq
      (norm_neg (inner ℂ u.val (W u.val)))
    have hu' : ‖u.val‖ = 1 := hu
    have hW : ‖inner ℂ u.val (W u.val)‖ ≤ ‖W‖ := by
      calc
        _ ≤ ‖u.val‖ * ‖W u.val‖ := norm_inner_le_norm _ _
        _ ≤ ‖u.val‖ * (‖W‖ * ‖u.val‖) :=
          mul_le_mul_of_nonneg_left (W.le_opNorm _) (norm_nonneg _)
        _ = _ := by simp [hu']
    have hle := h.trans hW
    change -(inner ℂ u.val (W u.val)).re ≤ ‖W‖ at hle
    linarith
  have hdiff : |p - q| ≤ d * (q - C + 1 + d) := by
    have hpoint (n : ℤ) : |(modeEnergy a l n - modeEnergy a k n) * ‖u.val n‖^2| ≤
        d * (modeEnergy a k n + 1 + d) * ‖u.val n‖^2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖u.val n‖)]
      exact mul_le_mul_of_nonneg_right (modeEnergy_abs_sub_le a k l n) (sq_nonneg _)
    apply abs_le.mpr
    constructor
    · have h := hasSum_le (fun n => (abs_le.mp (hpoint n)).1) hB.neg hs
      exact h
    · have h := hasSum_le (fun n => (abs_le.mp (hpoint n)).2) hs hB
      exact h
  exact hdiff.trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))

theorem level_transport_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D F : Submodule ℂ E) (h : D = F) (j : ℕ) (q : F → ℝ) :
    MinMax.level j (fun u : D => q ⟨u.val, h ▸ u.property⟩) = MinMax.level j q := by
  subst F
  rfl

theorem admissible_transport_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D F : Submodule ℂ E) (h : D = F) (j : ℕ) (q : F → ℝ) (hq : MinMax.Admissible j q) :
    MinMax.Admissible j (fun u : D => q ⟨u.val, h ▸ u.property⟩) := by
  subst F
  exact hq

/-- Local phase variation of the actual ordered Rayleigh levels. The estimate
uses the common maximal Fourier domain and does not assume smooth eigenbranches. -/
theorem level_fourierRayleigh_abs_sub_le {a k l s : ℝ} {W R S : FourierL2 →L[ℂ] FourierL2}
    (hi : Function.Injective R) (hj : Function.Injective S)
    (hR : ∀ u f, ShiftedSchrodinger a k s W u f ↔ R f = u)
    (hS : ∀ u f, ShiftedSchrodinger a l s W u f ↔ S f = u)
    (j : ℕ) [Nonempty (MinMax.Plane (ShiftedDomain R) j)] (hd : |l-k| < 1) :
    |MinMax.level j (fourierRayleigh S hj s) - MinMax.level j (fourierRayleigh R hi s)| ≤
      |l-k| * (MinMax.level j (fourierRayleigh R hi s) + ‖W‖ + 1 + |l-k|) := by
  let D := ShiftedDomain R
  let F := ShiftedDomain S
  have hDF : D = F := shiftedDomain_eq_of_momentum hR hS
  let q := fourierRayleigh R hi s
  let transport (u : D) : F := ⟨u.val, hDF ▸ u.property⟩
  let p (u : D) := fourierRayleigh S hj s (transport u)
  let d := |l-k|
  let B := d * (‖W‖ + 1 + d)
  have he : MinMax.level j p = MinMax.level j (fourierRayleigh S hj s) :=
    level_transport_submodule D F hDF j _
  have hq : MinMax.Admissible j q := fourierRayleigh_admissible hi hR j
  have hp : MinMax.Admissible j p :=
    admissible_transport_submodule D F hDF j _ (fourierRayleigh_admissible hj hS j)
  have hmin : 0 < 1 - d := sub_pos.mpr hd
  have hmax : 0 < 1 + d := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have hpoint (u : D) (hu : ‖u‖ = 1) : |p u - q u| ≤ d * (q u + ‖W‖ + 1 + d) :=
    fourierRayleigh_abs_sub_le hi hj hR hS u (transport u) rfl hu
  have hlo := MinMax.level_mono (hq.affine hmin.le (-B)) hp
    (fun u hu => by have h := (abs_le.mp (hpoint u hu)).1; dsimp only [B]; nlinarith only [h])
  have hhi := MinMax.level_mono hp (hq.affine hmax.le B)
    (fun u hu => by have h := (abs_le.mp (hpoint u hu)).2; dsimp only [B]; nlinarith only [h])
  rw [MinMax.level_add (by simpa only [add_zero] using hq.affine hmin.le 0),
    MinMax.level_smul hq hmin] at hlo
  rw [MinMax.level_add (by simpa only [add_zero] using hq.affine hmax.le 0),
    MinMax.level_smul hq hmax] at hhi
  rw [← he]
  apply abs_le.mpr
  constructor
  · dsimp only [B] at hlo
    nlinarith only [hlo]
  · dsimp only [B] at hhi
    nlinarith only [hhi]

end Maxwell.Hill
