import Maxwell.CellCount

/-! # Finite dimensionality of the fixed-energy electric Maxwell eigenspace -/

noncomputable section
namespace Maxwell.Fiber

open scoped InnerProductSpace

private theorem cellCurl_add {a : ℝ} {k : Wave} {u c v d : CellL2}
    (hu : CellCurl a k u c) (hv : CellCurl a k v d) :
    CellCurl a k (u + v) (c + d) := by
  intro n
  change curlL (wave a k n) (u n + v n) = c n + d n
  rw [map_add]
  exact congrArg₂ (· + ·) (hu n) (hv n)

private theorem cellCurl_zero_input {a : ℝ} {k : Wave} {c : CellL2}
    (h : CellCurl a k 0 c) : c = 0 := by
  apply lp.ext
  funext n
  have hn := h n
  change curlL (wave a k n) 0 = c n at hn
  simpa only [map_zero] using hn.symm

/-- The magnetic and electric fields of all Maxwell pairs at fixed cell energy. -/
def cellEigenpairSpace (a : ℝ) (k : Wave) (A : CellL2 →L[ℂ] CellL2) (z : ℂ) :
    Submodule ℂ (CellL2 × CellL2) where
  carrier := {p | CellCurl a k p.1 (A p.2) ∧ CellCurl a k p.2 (z • p.1)}
  zero_mem' := by
    have hz : CellCurl a k 0 0 := fun n => (curlL (wave a k n)).map_zero
    change CellCurl a k 0 (A 0) ∧ CellCurl a k 0 (z • (0 : CellL2))
    rw [map_zero, smul_zero]
    exact ⟨hz, hz⟩
  add_mem' := by
    intro p q hp hq
    change CellCurl a k p.1 (A p.2) ∧ CellCurl a k p.2 (z • p.1) at hp
    change CellCurl a k q.1 (A q.2) ∧ CellCurl a k q.2 (z • q.1) at hq
    exact ⟨by simpa only [Prod.fst_add, Prod.snd_add, map_add] using cellCurl_add hp.1 hq.1,
      by simpa only [Prod.fst_add, Prod.snd_add, smul_add] using cellCurl_add hp.2 hq.2⟩
  smul_mem' := by
    intro s p hp
    change CellCurl a k p.1 (A p.2) ∧ CellCurl a k p.2 (z • p.1) at hp
    change CellCurl a k (s • p.1) (A (s • p.2)) ∧ CellCurl a k (s • p.2) (z • (s • p.1))
    rw [map_smul, smul_comm z s p.1]
    exact ⟨hp.1.smul s, hp.2.smul s⟩

private def cellMagneticProjection (a : ℝ) (k : Wave)
    (A : CellL2 →L[ℂ] CellL2) (z : ℂ) : cellEigenpairSpace a k A z →ₗ[ℂ] CellL2 :=
  (LinearMap.fst ℂ CellL2 CellL2).comp (cellEigenpairSpace a k A z).subtype

private def cellElectricProjection (a : ℝ) (k : Wave)
    (A : CellL2 →L[ℂ] CellL2) (z : ℂ) : cellEigenpairSpace a k A z →ₗ[ℂ] CellL2 :=
  (LinearMap.snd ℂ CellL2 CellL2).comp (cellEigenpairSpace a k A z).subtype

/-- The entire subspace of electric fields admitting a magnetic partner at the
specified cell energy. -/
def cellElectricEigenspace (a : ℝ) (k : Wave) (A : CellL2 →L[ℂ] CellL2) (z : ℂ) :
    Submodule ℂ CellL2 :=
  (cellElectricProjection a k A z).range

theorem mem_cellElectricEigenspace_iff {a : ℝ} {k : Wave} {A : CellL2 →L[ℂ] CellL2}
    {z : ℂ} {E : CellL2} :
    E ∈ cellElectricEigenspace a k A z ↔
      ∃ H, CellCurl a k H (A E) ∧ CellCurl a k E (z • H) := by
  constructor
  · rintro ⟨⟨⟨H, E'⟩, hH, hE⟩, he⟩
    change E' = E at he
    subst E'
    exact ⟨H, hH, hE⟩
  · rintro ⟨H, hH, hE⟩
    exact ⟨⟨(H, E), hH, hE⟩, rfl⟩

/-- The positive fixed-energy electric eigenspace is finite dimensional.
Its dimension is bounded by three times the number of retained magnetic
Fourier modes. Both coordinate projections of the pair space are injective. -/
theorem finiteDimensional_cellElectricEigenspace {a : ℝ} (ha : 0 < a) (k : Wave)
    (A : CellL2 →L[ℂ] CellL2) {m z R : ℝ}
    (hm : 0 < m) (hA : ∀ u, m * ‖u‖ ^ 2 ≤ (inner ℂ u (A u)).re)
    (hz : 0 < z) (hR : ‖A‖ ^ 2 / m * z < R) :
    FiniteDimensional ℂ (cellElectricEigenspace a k A (z : ℂ)) ∧
      Module.finrank ℂ (cellElectricEigenspace a k A (z : ℂ)) ≤
        3 * (lowModes ha k R).card := by
  let M := cellMagneticProjection a k A (z : ℂ)
  let E := cellElectricProjection a k A (z : ℂ)
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hM : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨⟨u, v⟩, hu, hv⟩ hzero
    change u = 0 at hzero
    subst u
    have hAv : A v = 0 := cellCurl_zero_input hu
    have hnorm := hA v
    rw [hAv, inner_zero_right, Complex.zero_re] at hnorm
    have hv0 : v = 0 := by
      by_contra hne
      exact (not_lt_of_ge hnorm) (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hne)))
    exact Subtype.ext (Prod.ext rfl hv0)
  have hE : Function.Injective E := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨⟨u, v⟩, hu, hv⟩ hzero
    change v = 0 at hzero
    subst v
    have hzu : (z : ℂ) • u = 0 := cellCurl_zero_input hv
    exact Subtype.ext (Prod.ext ((smul_eq_zero.mp hzu).resolve_left hzC) rfl)
  have hS : ∀ u ∈ M.range, ∃ c, TransverseCurl a k u c ∧
      ‖c‖ ^ 2 ≤ (‖A‖ ^ 2 / m * z) * ‖u‖ ^ 2 := by
    rintro u ⟨⟨⟨u', v⟩, hu, hv⟩, he⟩
    change u' = u at he
    subst u'
    have hzorth : (z : ℂ) • u ∈ (curlKernel a k)ᗮ := hv.range_orthogonal
    have huorth : u ∈ (curlKernel a k)ᗮ := by
      simpa only [inv_smul_smul₀ hzC] using
        Submodule.smul_mem (curlKernel a k)ᗮ ((z : ℂ)⁻¹) hzorth
    refine ⟨A v, fun n => ⟨dot_eq_zero_of_mem_curlKernel_orthogonal huorth n, hu n⟩, ?_⟩
    have hw := congrArg Complex.re (hv.green hu)
    rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
      show (inner ℂ u u).re = ‖u‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) u] at hw
    have he : ‖v‖ ^ 2 ≤ z * ‖u‖ ^ 2 / m :=
      (le_div_iff₀ hm).mpr (by simpa only [mul_comm _ m] using (hA v).trans_eq hw.symm)
    calc
      ‖A v‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖v‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm v) 2
      _ ≤ ‖A‖ ^ 2 * (z * ‖u‖ ^ 2 / m) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
      _ = _ := by ring
  obtain ⟨hfinite, hdim⟩ := finrank_le_lowModes ha k M.range hR hS
  letI : FiniteDimensional ℂ M.range := hfinite
  let reconstruct : cellElectricEigenspace a k A (z : ℂ) ≃ₗ[ℂ] M.range :=
    (LinearEquiv.ofInjective E hE).symm.trans (LinearEquiv.ofInjective M hM)
  exact ⟨FiniteDimensional.of_injective reconstruct.toLinearMap reconstruct.injective,
    reconstruct.finrank_eq.trans_le hdim⟩

end Maxwell.Fiber
