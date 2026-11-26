import Maxwell.HillOrdering
import Maxwell.HillODEFiber

/-! # Ordered physical Hill bands and completeness of the fixed-phase fibers -/

noncomputable section
namespace Maxwell.Hill

open Set Metric Filter Module
open scoped BoundedContinuousFunction InnerProductSpace NNReal Topology ComplexConjugate

section ShiftIndependence

private theorem shiftedSchrodinger_change_shift {a k s : ℝ} (t : ℝ)
    {W : FourierL2 →L[ℂ] FourierL2} {u f : FourierL2}
    (h : ShiftedSchrodinger a k s W u f) :
    ShiftedSchrodinger a k t W u (f + ((t-s : ℝ) : ℂ) • u) := by
  intro n
  have hn := h n
  change ((s + modeEnergy a k n : ℝ) : ℂ) * u n + W u n = f n at hn
  change ((t + modeEnergy a k n : ℝ) : ℂ) * u n + W u n =
    f n + (((t-s : ℝ) : ℂ) * u n)
  push_cast at hn ⊢
  linear_combination hn

private theorem shiftedSchrodinger_of_fourierEigen {a k E : ℝ} (s : ℝ)
    {W : FourierL2 →L[ℂ] FourierL2} {u : FourierL2} (h : FourierEigen a k W E u) :
    ShiftedSchrodinger a k s W u (((E + s : ℝ) : ℂ) • u) := by
  intro n
  have hn := h n
  change ((0 + modeEnergy a k n : ℝ) : ℂ) * u n + W u n = (E : ℂ) * u n at hn
  change ((s + modeEnergy a k n : ℝ) : ℂ) * u n + W u n = ((E+s : ℝ) : ℂ) * u n
  simp only [zero_add] at hn
  push_cast
  linear_combination hn

private theorem shiftedDomain_le_of_shift {a k s t : ℝ} {W R S : FourierL2 →L[ℂ] FourierL2}
    (hR : ∀ u f, ShiftedSchrodinger a k s W u f ↔ R f = u)
    (hS : ∀ u f, ShiftedSchrodinger a k t W u f ↔ S f = u) :
    ShiftedDomain R ≤ ShiftedDomain S := by
  rintro u ⟨f, hf⟩
  exact ⟨f + ((t-s : ℝ) : ℂ) • u, (hS _ _).mp
    (shiftedSchrodinger_change_shift t ((hR _ _).mpr hf))⟩

/-- Two shifts of the same maximal physical operator give the same form domain. -/
theorem shiftedDomain_eq_of_shift {a k s t : ℝ} {W R S : FourierL2 →L[ℂ] FourierL2}
    (hR : ∀ u f, ShiftedSchrodinger a k s W u f ↔ R f = u)
    (hS : ∀ u f, ShiftedSchrodinger a k t W u f ↔ S f = u) :
    ShiftedDomain R = ShiftedDomain S :=
  le_antisymm (shiftedDomain_le_of_shift hR hS) (shiftedDomain_le_of_shift hS hR)

private theorem schrodingerOperator_eq_of_shift {a k s t : ℝ} {W R S : FourierL2 →L[ℂ] FourierL2}
    (hi : Function.Injective R) (hj : Function.Injective S)
    (hR : ∀ u f, ShiftedSchrodinger a k s W u f ↔ R f = u)
    (hS : ∀ u f, ShiftedSchrodinger a k t W u f ↔ S f = u)
    (u : ShiftedDomain R) (v : ShiftedDomain S) (huv : u.val = v.val) :
    schrodingerOperator R hi s u = schrodingerOperator S hj t v := by
  apply lp.ext
  funext n
  have hr := ((hR _ _).mpr (apply_shiftedOperator R hi u)) n
  have hs := ((hS _ _).mpr (apply_shiftedOperator S hj v)) n
  change ((s + modeEnergy a k n : ℝ) : ℂ) * u.val n + W u.val n = shiftedOperator R hi u n at hr
  change ((t + modeEnergy a k n : ℝ) : ℂ) * v.val n + W v.val n = shiftedOperator S hj v n at hs
  change shiftedOperator R hi u n - (s : ℂ) * u.val n =
    shiftedOperator S hj v n - (t : ℂ) * v.val n
  rw [← hr, ← hs, huv]
  push_cast
  ring

private theorem level_transport (D F : Submodule ℂ FourierL2) (h : D = F) (j : ℕ) (q : F → ℝ) :
    MinMax.level j (fun u : D => q ⟨u.val, h ▸ u.property⟩) = MinMax.level j q := by
  subst F
  rfl

/-- The variational levels of the unshifted operator are independent of the
scalar used to construct its compact inverse. -/
theorem level_fourierRayleigh_eq_of_shift {a k s t : ℝ} {W R S : FourierL2 →L[ℂ] FourierL2}
    (hi : Function.Injective R) (hj : Function.Injective S)
    (hR : ∀ u f, ShiftedSchrodinger a k s W u f ↔ R f = u)
    (hS : ∀ u f, ShiftedSchrodinger a k t W u f ↔ S f = u) (j : ℕ) :
    MinMax.level j (fourierRayleigh R hi s) = MinMax.level j (fourierRayleigh S hj t) := by
  let h := shiftedDomain_eq_of_shift hR hS
  rw [← level_transport (ShiftedDomain R) (ShiftedDomain S) h j]
  congr 1
  funext u
  let v : ShiftedDomain S := ⟨u.val, h ▸ u.property⟩
  change (inner ℂ u.val (schrodingerOperator R hi s u)).re =
    (inner ℂ v.val (schrodingerOperator S hj t v)).re
  rw [schrodingerOperator_eq_of_shift hi hj hR hS u v rfl]

end ShiftIndependence

section Physical

variable {P : ℝ} [Fact (0 < P)]

/-- A shift greater than the operator norm of the bounded multiplication term. -/
def physicalBandShift (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) : ℝ :=
  ‖fourierPotential (descendPotential V hV)‖ + 1

private theorem norm_lt_physicalBandShift (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) :
    ‖fourierPotential (descendPotential V hV)‖ < physicalBandShift V hV := by
  unfold physicalBandShift
  linarith

/-- The chosen ordered spectral realization at a fixed physical momentum. -/
structure PhysicalOrderedSpectrum (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) (k : ℝ) where
  inverse : FourierL2 →L[ℂ] FourierL2
  injective : Function.Injective inverse
  levels : ℕ → ℝ
  basis : HilbertBasis ℕ ℂ FourierL2
  positive : inverse.IsPositive
  graph : ∀ u f, ShiftedSchrodinger (2 * Real.pi / P) k (physicalBandShift V hV)
    (fourierPotential (descendPotential V hV)) u f ↔ inverse f = u
  ordered : Monotone levels
  variational : ∀ n, MinMax.level n (fourierRayleigh inverse injective (physicalBandShift V hV)) = levels n
  eigen : ∀ n, FourierEigen (2 * Real.pi / P) k
    (fourierPotential (descendPotential V hV)) (levels n) (basis n)

/-- Select an ordered realization using the compact physical inverse, whose
eigenbasis and multiplicities are provided by the variational ordering theorem. -/
def physicalOrderedSpectrum (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) (k : ℝ) :
    PhysicalOrderedSpectrum V hV k := Classical.choice (by
  obtain ⟨R, hi, levels, B, _, hpos, hR, hmono, h⟩ :=
    exists_physical_ordered_levels k V hV (norm_lt_physicalBandShift V hV)
  exact ⟨⟨R, hi, levels, B, hpos, hR, hmono, fun n => (h n).1, fun n => (h n).2⟩⟩)

/-- The physical ordered energy at a given momentum, indexed from zero. -/
def physicalBandLevel (j : ℕ) (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) (k : ℝ) : ℝ :=
  (physicalOrderedSpectrum V hV k).levels j

theorem physicalBandLevel_ordered (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) (k : ℝ) :
    Monotone (fun j => physicalBandLevel j V hV k) :=
  (physicalOrderedSpectrum V hV k).ordered

/-- Any shifted inverse realizing the physical graph gives the same physical band levels. -/
theorem physicalBandLevel_eq_variational_of_shift (j : ℕ) (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P)
    (k s : ℝ) (R : FourierL2 →L[ℂ] FourierL2) (hi : Function.Injective R)
    (hR : ∀ u f, ShiftedSchrodinger (2 * Real.pi / P) k s (fourierPotential (descendPotential V hV)) u f ↔
      R f = u) :
    physicalBandLevel j V hV k = MinMax.level j (fourierRayleigh R hi s) := by
  let B := physicalOrderedSpectrum V hV k
  exact (B.variational j).symm.trans
    (level_fourierRayleigh_eq_of_shift B.injective hi B.graph hR j)

private theorem basisVector_mem_shiftedDomain (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) (k : ℝ)
    (n : ℕ) :
    (physicalOrderedSpectrum V hV k).basis n ∈ ShiftedDomain (physicalOrderedSpectrum V hV k).inverse := by
  let B := physicalOrderedSpectrum V hV k
  refine ⟨((B.levels n + physicalBandShift V hV : ℝ) : ℂ) • B.basis n, (B.graph _ _).mp ?_⟩
  exact shiftedSchrodinger_of_fourierEigen _ (B.eigen n)

theorem physicalBandPlane_nonempty (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) (k : ℝ) (j : ℕ) :
    Nonempty (MinMax.Plane (ShiftedDomain (physicalOrderedSpectrum V hV k).inverse) j) := by
  let B := physicalOrderedSpectrum V hV k
  let e (i : Fin (j+1)) : ShiftedDomain B.inverse :=
    ⟨B.basis i.val, basisVector_mem_shiftedDomain V hV k i.val⟩
  have hind : LinearIndependent ℂ e := by
    apply LinearIndependent.of_comp (ShiftedDomain B.inverse).subtype
    exact B.basis.orthonormal.linearIndependent.comp Fin.val Fin.val_injective
  exact ⟨⟨Submodule.span ℂ (Set.range e), ⟨Basis.span hind⟩⟩⟩

/-- Every ordered variational level has the prescribed physical Floquet multiplier. -/
theorem physicalBandLevel_discriminant (j : ℕ) (V : ℝ →ᵇ ℝ)
    (hV : Function.Periodic V P) (k : ℝ) :
    discriminant (V.continuous.sub continuous_const :
      Continuous (fun x => V x - physicalBandLevel j V hV k))
      (Fact.out : 0 < P) (fun x => by simp only [hV x]) = 2 * Real.cos (P*k) := by
  let B := physicalOrderedSpectrum V hV k
  have hne : B.basis j ≠ 0 := B.basis.orthonormal.ne_zero j
  exact discriminant_of_fourierEigen k V hV (physicalBandLevel j V hV k) (B.basis j) hne (B.eigen j)

private theorem inverse_eigen_of_nonzero_fourierEigen {a k s E : ℝ}
    {W R : FourierL2 →L[ℂ] FourierL2} {u : FourierL2}
    (hR : ∀ v f, ShiftedSchrodinger a k s W v f ↔ R f = v)
    (hu : u ≠ 0) (h : FourierEigen a k W E u) :
    R u = (((E+s : ℝ) : ℂ)⁻¹) • u := by
  have hm : E + s ≠ 0 := by
    intro hz
    have hh := (hR _ _).mp (shiftedSchrodinger_of_fourierEigen s h)
    rw [hz, Complex.ofReal_zero, zero_smul, map_zero] at hh
    exact hu hh.symm
  exact (fourierEigen_iff_inverse_eigen hR hm u).mp h

/-- Every root of the fixed-phase discriminant equation occurs among the
physical ordered levels, including roots at the endpoints of the phase range. -/
theorem exists_physicalBandLevel_of_discriminant (k : ℝ) (V : ℝ →ᵇ ℝ)
    (hV : Function.Periodic V P) (E : ℝ)
    (hΔ : discriminant (V.continuous.sub continuous_const : Continuous (fun x => V x - E))
      (Fact.out : 0 < P) (fun x => by simp only [hV x]) = 2 * Real.cos (P*k)) :
    ∃ j, physicalBandLevel j V hV k = E := by
  obtain ⟨u, hu, he⟩ := fourierEigen_of_discriminant k V hV E hΔ
  let B := physicalOrderedSpectrum V hV k
  obtain ⟨j, hj⟩ : ∃ j, B.basis.repr u j ≠ 0 := by
    by_contra! hz
    apply hu
    apply B.basis.repr.injective
    rw [map_zero]
    apply lp.ext
    funext j
    simpa only [lp.coeFn_zero, Pi.zero_apply] using hz j
  have hU := inverse_eigen_of_nonzero_fourierEigen B.graph hu he
  have hB := inverse_eigen_of_nonzero_fourierEigen B.graph
    (B.basis.orthonormal.ne_zero j) (B.eigen j)
  have hsym := B.positive.inner_left_eq_inner_right (B.basis j) u
  have hc : conj ((((B.levels j + physicalBandShift V hV : ℝ) : ℂ))⁻¹) =
      (((B.levels j + physicalBandShift V hV : ℝ) : ℂ))⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  rw [hB, hU, inner_smul_left, inner_smul_right, hc, ← B.basis.repr_apply_apply] at hsym
  have hi := mul_right_cancel₀ hj hsym
  refine ⟨j, ?_⟩
  exact add_right_cancel (Complex.ofReal_injective (inv_injective hi))

/-- Local momentum comparison for the canonically indexed levels. -/
theorem physicalBandLevel_abs_sub_le (j : ℕ) (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P)
    (k l : ℝ) (hd : |l-k| < 1) :
    |physicalBandLevel j V hV l - physicalBandLevel j V hV k| ≤ |l-k| *
      (physicalBandLevel j V hV k + ‖fourierPotential (descendPotential V hV)‖ + 1 + |l-k|) := by
  let R := physicalOrderedSpectrum V hV k
  let S := physicalOrderedSpectrum V hV l
  letI : Nonempty (MinMax.Plane (ShiftedDomain R.inverse) j) := physicalBandPlane_nonempty V hV k j
  have h := level_fourierRayleigh_abs_sub_le R.injective S.injective R.graph S.graph j hd
  rw [R.variational, S.variational] at h
  exact h

theorem physicalBandLevel_continuous (j : ℕ) (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) :
    Continuous (physicalBandLevel j V hV) := by
  apply continuous_iff_continuousAt.mpr
  intro k
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let F := physicalBandLevel j V hV
  let C := |F k| + ‖fourierPotential (descendPotential V hV)‖ + 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min 1 (ε/C), lt_min zero_lt_one (div_pos hε hC), fun l hl => ?_⟩
  rw [Real.dist_eq] at hl ⊢
  have h₁ : |l-k| < 1 := hl.trans_le (min_le_left _ _)
  have hh := physicalBandLevel_abs_sub_le j V hV k l h₁
  have hsum : F k + ‖fourierPotential (descendPotential V hV)‖ + 1 + |l-k| ≤ C := by
    dsimp only [C]
    linarith [le_abs_self (F k)]
  refine (hh.trans (mul_le_mul_of_nonneg_left hsum (abs_nonneg _))).trans_lt ?_
  exact (lt_div_iff₀ hC).mp (hl.trans_le (min_le_right _ _))

/-- Physical bands indexed by the dimensionless phase rather than momentum. -/
def physicalBandPhase (j : ℕ) (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) (θ : ℝ) : ℝ :=
  physicalBandLevel j V hV (θ / P)

theorem physicalBandPhase_discriminant (j : ℕ) (V : ℝ →ᵇ ℝ)
    (hV : Function.Periodic V P) (θ : ℝ) :
    discriminant (V.continuous.sub continuous_const :
      Continuous (fun x => V x - physicalBandPhase j V hV θ))
      (Fact.out : 0 < P) (fun x => by simp only [hV x]) = 2 * Real.cos θ := by
  have hθ : P * (θ / P) = θ := by field_simp [(Fact.out : 0 < P).ne']
  simpa only [physicalBandPhase, hθ] using physicalBandLevel_discriminant j V hV (θ/P)

/-- A canonical ordered phase branch is Lipschitz on the entire closed
Brillouin phase interval, with no differentiability assumption at the endpoints. -/
theorem physicalBandPhase_lipschitz (j : ℕ) (V : ℝ →ᵇ ℝ)
    (hV : Function.Periodic V P) :
    ∃ L : ℝ≥0, LipschitzOnWith L (physicalBandPhase j V hV) (Icc (-Real.pi) Real.pi) := by
  let E := physicalBandPhase j V hV
  let W := fourierPotential (descendPotential V hV)
  have hc : Continuous E := (physicalBandLevel_continuous j V hV).comp (continuous_id.div_const P)
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (-Real.pi) Real.pi)).exists_bound_of_continuousOn
    hc.continuousOn
  let U := max B 0
  have hU : 0 ≤ U := le_max_right _ _
  let C := max (U + ‖W‖ + 2) (2*U)
  have hC : 0 ≤ C := (mul_nonneg (by norm_num) hU).trans (le_max_right _ _)
  have hP : 0 < P := Fact.out
  refine ⟨⟨C/P, div_nonneg hC hP.le⟩, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq]
  change |E x-E y| ≤ (C/P) * |x-y|
  let δ := |x / P - y / P|
  have hδ : δ = |x-y| / P := by rw [show δ = |x / P - y / P| from rfl, ← sub_div, abs_div, abs_of_pos hP]
  suffices habs : |E x-E y| ≤ δ*C by
    rw [hδ] at habs
    exact habs.trans_eq (by ring)
  have hEx : |E x| ≤ U := by simpa only [Real.norm_eq_abs] using (hB x hx).trans (le_max_left _ _)
  have hEy : |E y| ≤ U := by simpa only [Real.norm_eq_abs] using (hB y hy).trans (le_max_left _ _)
  by_cases hs : δ < 1
  · have h := physicalBandLevel_abs_sub_le j V hV (y/P) (x/P) hs
    change |E x-E y| ≤ δ * (E y + ‖W‖ + 1 + δ) at h
    have heU : E y ≤ U := (le_abs_self _).trans hEy
    have hsC : E y + ‖W‖ + 1 + δ ≤ C :=
      (show E y + ‖W‖ + 1 + δ ≤ U + ‖W‖ + 2 by linarith).trans (le_max_left _ _)
    exact h.trans (mul_le_mul_of_nonneg_left hsC (abs_nonneg _))
  · have hδ₁ : 1 ≤ δ := le_of_not_gt hs
    calc
      |E x-E y| ≤ |E x - 0| + |0 - E y| := abs_sub_le _ _ _
      _ ≤ 2*U := by simp only [sub_zero, zero_sub, abs_neg]; linarith
      _ ≤ C := le_max_right _ _
      _ ≤ δ*C := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hδ₁ hC

/-- Every physical discriminant root at phase `θ` is one of the phase levels. -/
theorem exists_physicalBandPhase_of_discriminant (θ : ℝ) (V : ℝ →ᵇ ℝ)
    (hV : Function.Periodic V P) (E : ℝ)
    (hΔ : discriminant (V.continuous.sub continuous_const : Continuous (fun x => V x - E))
      (Fact.out : 0 < P) (fun x => by simp only [hV x]) = 2 * Real.cos θ) :
    ∃ j, physicalBandPhase j V hV θ = E := by
  have hθ : P * (θ / P) = θ := by field_simp [(Fact.out : 0 < P).ne']
  exact exists_physicalBandLevel_of_discriminant (θ/P) V hV E (by simpa only [hθ] using hΔ)

end Physical
end Maxwell.Hill
