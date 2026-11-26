import Maxwell.TwoStageGrating
import Maxwell.PoleAdmission
import Maxwell.RegularAdmissionPhysical
import Maxwell.UnitCellSeed
import Maxwell.FiberExclusion

/-! # An arbitrarily weak smooth scalar Maxwell seed with a closed gap -/

noncomputable section
namespace Maxwell

open Set Separation Separation.Smooth
open scoped BoundedContinuousFunction ContDiff

private def regularIndexAxes (b : ℕ) (q : RegularBandIndex b) : Axis → ℕ :=
  ![(q.2.1 : ℕ), (q.2.2.1 : ℕ), (q.2.2.2 : ℕ)]

private theorem twoStage_gap {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1 / 100)
    (g : Hill.TwoStageGrating v) :
    ∃ l r : ℝ, 1 < l ∧ l < r ∧ r < 2 ∧
      Disjoint (Icc l r)
        (profileAdmittedEnergies (by exact_mod_cast g.P₂_pos : (0 : ℝ) < (g.P₂ : ℝ))
          g.V₂ g.V₂_periodic) := by
  have hP₁ : (0 : ℝ) < (g.P₁ : ℝ) := by exact_mod_cast g.P₁_pos
  have hP₂ : (0 : ℝ) < (g.P₂ : ℝ) := by exact_mod_cast g.P₂_pos
  letI : Fact (0 < (g.P₁ : ℝ)) := ⟨hP₁⟩
  letI : Fact (0 < (g.P₂ : ℝ)) := ⟨hP₂⟩
  obtain ⟨n, hn⟩ := g.period_divides
  have hnpos : 0 < n := by
    by_contra! hn₀
    have hz : n = 0 := Nat.eq_zero_of_le_zero hn₀
    rw [hz, mul_zero] at hn
    exact g.P₂_pos.ne' hn
  have hPT : (g.P₂ : ℝ) = (n : ℝ) * (g.P₁ : ℝ) := by
    rw [mul_comm]
    exact_mod_cast hn
  let pole : PoleBandIndex g.b₁ → Set ℝ :=
    poleReferenceSet g.V₁ g.V₁_periodic g.w₁ v g.τ g.ζ
  let poleSum : PoleBandIndex g.b₁ → ℝ → ℝ :=
    poleReferenceSum g.V₁ g.V₁_periodic
  let reg (q : RegularBandIndex g.b₂) : RegularBandFiber :=
    regularFiber g.τ g.w₂ q.1
      (physicalReferenceLevel g.V₂ g.V₂_periodic (regularIndexAxes g.b₂ q) 0)
  let admitted := profileAdmittedEnergies hP₂ g.V₂ g.V₂_periodic
  have hreg (q : RegularBandIndex g.b₂) : (reg q).Estimates v g.τ g.w₂ :=
    physicalRegularFiber_estimates g.V₂ g.V₂_periodic g.V₂_bound hv' g.τ_pos g.w₂_small
      q.1 (regularIndexAxes g.b₂ q) 0
  have hcover : admitted ∩ Icc 1 2 ⊆ (⋃ i, pole i) ∪ (⋃ i, Prod.snd '' (reg i).points) := by
    rintro z ⟨⟨k, _, t, ht, had⟩, hz⟩
    by_cases hnear : ∃ m : Axis, |t - principalAxes m| ≤ g.τ
    · obtain ⟨m, hm⟩ := hnear
      obtain ⟨q, hq⟩ := pole_mem_referenceSet_of_admission g.P₁_pos hP₂ hnpos hPT
        g.V₁ g.V₂ g.V₁_periodic g.V₂_periodic hv' g.V₁_bound g.V₂_bound
        (fun x => (abs_sub_comm _ _).trans_le (g.close x)) g.w₁_pos.le g.τ_le_quarter
        g.clipping_margin g.width₁ k hz ht hm had
      exact Or.inl (mem_iUnion.mpr ⟨q, hq⟩)
    · have haway (i : Axis) : g.τ ≤ |principalDenominator t i| :=
        (lt_of_not_ge fun hi => hnear ⟨i, hi⟩).le
      obtain ⟨c, hc⟩ := exists_mem_regularChamber ht haway
      obtain ⟨j, hj⟩ := regularFiber_admits_of_profile g.P₂_pos
        g.V₂ g.V₂_periodic g.V₂_bound hv' g.τ_pos le_rfl g.w₂_small g.width₂ hc hz k had
      let q : RegularBandIndex g.b₂ := ⟨c,j 0,j 1,j 2⟩
      have hq : regularIndexAxes g.b₂ q = fun i => (j i : ℕ) := by
        funext i
        fin_cases i <;> rfl
      refine Or.inr (mem_iUnion.mpr ⟨q, (t,z), ?_, rfl⟩)
      change (t,z) ∈ (regularFiber g.τ g.w₂ c
        (physicalReferenceLevel g.V₂ g.V₂_periodic (regularIndexAxes g.b₂ q) 0)).points
      rw [hq]
      exact hj
  obtain ⟨_, _, _, radius, x, _, hr, hx, hx', hgap⟩ :=
    seed_cover_and_gap (show 0 < g.b₁ from Nat.add_pos_right g.P₁ (by decide))
      hv.le hv' g.ζ_pos.le g.ζ_le_τ g.w₁_pos.le g.w₂_pos.le g.τ_def g.stage₁_budget
      g.stage₂_budget pole poleSum (fun _ _ hz => hz)
      (fun q z _ z' _ => poleReferenceSum_abs_sub_le g.V₁ g.V₁_periodic g.V₁_bound q z z')
      reg hreg admitted hcover
  exact ⟨x - radius, x + radius, hx, by linarith, hx', hgap⟩

/-- Arbitrarily small contrast permits a smooth unit-periodic scalar dielectric
with a closed interval of positive squared frequencies excluded in every
unit Bloch fiber and in the whole-space Maxwell operator. -/
theorem exists_smooth_unit_scalar_seed {α : ℝ} (hα : 0 < α) :
    ∃ ε : Space →ᵇ ℝ, ∃ hpε : Bloch.Periodic 1 (fun x => (ε x : ℂ)), ∃ l r : ℝ,
      IsDielectric ε α ∧ ContDiff ℝ ∞ (ε : Space → ℝ) ∧
      (∀ x, ε x ∈ Icc (1/8 : ℝ) 4) ∧ 0 < l ∧ l < r ∧
      (∀ k ∈ Bloch.momentumBox 1, ∀ e ∈ Icc l r,
        Fiber.NoCellMode (2 * Real.pi) k (Fiber.cellMaterial one_ne_zero ε hpε) (e : ℂ)) ∧
      ∀ e ∈ Icc l r, RealResolvent ε e := by
  let s : ℝ := min (α / 64) (1 / 20)
  let v : ℝ := s ^ 2
  have hs : 0 < s := lt_min (by positivity) (by norm_num)
  have hv : 0 < v := sq_pos_of_pos hs
  have hv' : v ≤ 1 / 100 :=
    (pow_le_pow_left₀ hs.le (min_le_right (α / 64) (1 / 20)) 2).trans (by norm_num)
  have hcontrast : 32 * Real.sqrt v < α := by
    change 32 * Real.sqrt (s ^ 2) < α
    rw [Real.sqrt_sq hs.le]
    have hle : s ≤ α / 64 := min_le_left _ _
    linarith only [hle, hα]
  obtain ⟨g⟩ := Hill.exists_twoStageGrating hv hv'
  obtain ⟨a,b,ha,hab,_,hgap⟩ := twoStage_gap hv hv' g
  have hZ (z : ℝ) (hz : z ∈ Icc a b) : 0 < z := zero_lt_one.trans (ha.trans_le hz.1)
  obtain ⟨ε,hpε,hε,hsε,hboxε,hex⟩ :=
    exists_unit_scalar_seed_with_cell_exclusion_of_profile_hill_exclusion
      g.P₂_pos hv hv' hcontrast g.V₂ g.V₂_smooth g.V₂_periodic g.V₂_bound
      (Z := Icc a b) isCompact_Icc hZ
      (fun k hk z hz t ht had => Set.disjoint_left.mp hgap hz ⟨k,hk,t,ht,had⟩)
  let D := (g.P₂ : ℝ) ^ 2
  have hD : 0 < D := sq_pos_of_pos (by exact_mod_cast g.P₂_pos)
  have hl : 0 < D * a := mul_pos hD (zero_lt_one.trans ha)
  have hunit (k : Bloch.Space) (hk : k ∈ Bloch.momentumBox 1)
      (e : ℝ) (he : e ∈ Icc (D * a) (D * b)) :
      Fiber.NoCellMode (2 * Real.pi) k (Fiber.cellMaterial one_ne_zero ε hpε) (e : ℂ) := by
    have hnative : e / D ∈ Icc a b :=
      ⟨(le_div_iff₀ hD).mpr (by simpa only [mul_comm a D] using he.1),
        (div_le_iff₀ hD).mpr (by simpa only [mul_comm b D] using he.2)⟩
    have hscaled := hex k hk (e / D) hnative
    change Fiber.NoCellMode (2 * Real.pi) k (Fiber.cellMaterial one_ne_zero ε hpε)
      (((D * (e / D) : ℝ)) : ℂ) at hscaled
    have heq : D * (e / D) = e := by field_simp
    rwa [heq] at hscaled
  refine ⟨ε,hpε,D*a,D*b,hε,hsε,hboxε,hl,mul_lt_mul_of_pos_left hab hD,hunit,?_⟩
  intro e he
  have hpos : 0 < e := hl.trans_le he.1
  apply realResolvent_of_noCellMode zero_lt_one ε
    (by norm_num : (0 : ℝ) < 1/8) (fun x => (hboxε x).1) hpε hpos.ne'
  intro k hk
  simpa only [div_one] using hunit k hk e he

end Maxwell
