import Maxwell.SobolevBootstrap
import Maxwell.ElectricMaterialDerivative

/-! # All-order regularity of weak Maxwell modes for smooth positive diagonal materials -/
noncomputable section
namespace Maxwell.Fiber
open scoped BoundedContinuousFunction ContDiff InnerProductSpace

private def constAction (s : ℂ) : CellL2 →L[ℂ] CellL2 := s • ContinuousLinearMap.id ℂ CellL2

private def smoothActions {T : ℝ} (hT : T ≠ 0) : Set (CellL2 →L[ℂ] CellL2) :=
  {A | (∃ (b : Axis → Bloch.Space →ᵇ ℝ) (hp : ∀ i, Bloch.Periodic T (fun x => (b i x : ℂ))),
    (∀ i, ContDiff ℝ ∞ (b i : Bloch.Space → ℝ)) ∧ A = diagonalMaterial hT b hp) ∨
    ∃ s : ℂ, A = constAction s}

private theorem smoothActions_productRule {T : ℝ} (hT : T ≠ 0) : CellProductRule (smoothActions hT) := by
  rintro A (⟨b,hp,hs,rfl⟩ | ⟨s,rfl⟩)
  · obtain ⟨d,hd,hds,hder⟩ := smooth_diagonalMaterial_derivatives hT b hp hs
    obtain ⟨C,hC,hLip⟩ := directional_lipschitz_of_contDiff_periodic hT b hp
      (fun i => (hs i).of_le (WithTop.coe_le_coe.mpr le_top))
    refine ⟨fun j => diagonalMaterial hT (d j) (hd j),
      fun j => Or.inl ⟨d j,hd j,hds j,rfl⟩, ?_⟩
    exact fun _ hu => cellDerivative_diagonalMaterial hT b hp d hd hder hC hLip hu
  · refine ⟨fun _ => constAction 0, fun _ => Or.inr ⟨0,rfl⟩, fun u hu => ⟨hu.smul s, ?_⟩⟩
    intro j
    change cellDerivative (hu.smul s) j = s • cellDerivative hu j + (0 : ℂ) • u
    rw [cellDerivative_smul, zero_smul, add_zero]

private theorem constAction_sourceRegularity {a z : ℝ} (ha : 0 < a) (k : Wave) (hz : 0 < z) :
    SourceRegularity a k (constAction (z : ℂ)) := by
  intro H E F d hH hE hF
  have hcoer (u : CellL2) : z*‖u‖^2 ≤ (inner ℂ u (constAction (z : ℂ) u)).re := by
    change _ ≤ (inner ℂ u ((z : ℂ) • u)).re
    have hn : (inner ℂ u u).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
    rw [inner_smul_right, Complex.re_ofReal_mul, hn]
  exact (cellH1_of_inhomogeneousCellCurl ha k _ hz (le_refl 0) hcoer (fun j t _ u => by
    change ‖cellDifference j t ((z : ℂ) • u) - (z : ℂ) • cellDifference j t u‖ ≤ _
    rw [map_smul, sub_self, norm_zero, zero_mul])
    hH hE hF).1

/-- At a positive energy of a smooth, uniformly positive diagonal dielectric,
both weak fields have all integer Sobolev orders in the periodic gauge. -/
theorem cellSobolev_of_smooth_diagonal_mode {T : ℝ} (hT : 0 < T) (k : Wave)
    (b : Axis → Bloch.Space →ᵇ ℝ) (hp : ∀ i, Bloch.Periodic T (fun x => (b i x : ℂ)))
    (hs : ∀ i, ContDiff ℝ ∞ (b i : Bloch.Space → ℝ))
    {m z : ℝ} (hm : 0 < m) (hmin : ∀ i x, m ≤ b i x) (hz : 0 < z)
    {H E : CellL2} (hH : CellCurl (2*Real.pi/T) k H (diagonalMaterial hT.ne' b hp E))
    (hE : CellCurl (2*Real.pi/T) k E ((z : ℂ) • H)) (n : ℕ) : CellSobolev n H ∧ CellSobolev n E := by
  let A := diagonalMaterial hT.ne' b hp
  let B := constAction (z : ℂ)
  have ha : 0 < 2*Real.pi/T := by positivity
  have hreg : SourceRegularity (2*Real.pi/T) k A := by
    obtain ⟨C,hC,hLip⟩ := directional_lipschitz_of_contDiff_periodic hT.ne' b hp
      (fun i => (hs i).of_le (WithTop.coe_le_coe.mpr le_top))
    intro H E F d h₁ h₂ h₃
    exact (cellH1_of_inhomogeneousCellCurl ha k A hm hC
      (diagonalMaterial_coercive hT.ne' b hp hmin)
      (diagonalMaterial_diff_commutator_le hT.ne' b hp hC hLip) h₁ h₂ h₃).1
  exact cellSobolev_of_curl_system (smoothActions_productRule hT.ne')
    (A := A) (B := B) (Or.inl ⟨b,hp,hs,rfl⟩) (Or.inr ⟨(z : ℂ),rfl⟩)
    hreg (constAction_sourceRegularity ha k hz) n (F := 0) (G := 0)
    (by simpa only [add_zero] using hH) (by simpa only [add_zero] using hE)
    (cellSobolev_zero n) (cellSobolev_zero n)

end Maxwell.Fiber
