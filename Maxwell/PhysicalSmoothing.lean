import Maxwell.FiberExclusion
import Maxwell.CellSmoothing
import Maxwell.MaterialSmoothing

/-! # Uniform physical gap retention under cellwise L¹ smoothing -/

noncomputable section
namespace Maxwell

open Set Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal Topology InnerProductSpace

local instance physicalSmoothingMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- A measurable limiting cell material with a mode-free compact positive
energy set gives the same whole-space spectral exclusion for all sufficiently
large continuous approximants. L¹ convergence is imposed on the reciprocal
dielectrics on the torus. The threshold works for every energy in the set. -/
theorem eventually_realResolvent_of_reciprocal_l1 {T : ℝ} (hT : 0 < T)
    (ε : ℕ → Space →ᵇ ℝ) (hp : ∀ n, Bloch.Periodic T (fun x => (ε n x : ℂ)))
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hl : ∀ n x, m ≤ ε n x) (hh : ∀ n x, ε n x ≤ M)
    (r : Bloch.BrillouinTorus → ℝ) (hr : AEMeasurable r volume)
    (hrl : ∀ᵐ q ∂volume, M⁻¹ ≤ r q) (hrh : ∀ᵐ q ∂volume, r q ≤ m⁻¹)
    (hconv : Tendsto (fun n => eLpNorm
      (Fiber.materialReciprocalOnTorus hT.ne' (ε n) (hp n) - r) 1 volume) atTop (𝓝 0))
    {Z : Set ℝ} (hZ : IsCompact Z) (hz : ∀ z ∈ Z, 0 < z)
    (hexcl : ∀ k ∈ Bloch.momentumBox T, ∀ z ∈ Z,
      Fiber.NoCellMode (2 * Real.pi / T) k
        (Fiber.conjugateReciprocal Fiber.cellFourier r hr (inv_pos.mpr hM) hrl) (z : ℂ)) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ Z, RealResolvent (ε n) z := by
  let F := Fiber.cellFourier
  let rn (n : ℕ) := Fiber.materialReciprocalOnTorus hT.ne' (ε n) (hp n)
  let A (n : ℕ) := Fiber.cellMaterial hT.ne' (ε n) (hp n)
  let B := Fiber.conjugateReciprocal F r hr (inv_pos.mpr hM) hrl
  have hco (n : ℕ) := Fiber.cellMaterial_coercive hT.ne' (ε n) (hp n) (hl n)
  have hbound (n : ℕ) := Fiber.norm_cellMaterial_le_of_pointwise hT.ne' (ε n) (hp n)
    (fun x => (hm.trans_le (hl n x)).le) (hh n)
  have hnmeas (n : ℕ) : AEMeasurable (rn n) volume :=
    Fiber.materialReciprocalOnTorus_aemeasurable hT.ne' (ε n) (hp n)
  have hnlow (n : ℕ) : ∀ᵐ q ∂volume, M⁻¹ ≤ rn n q :=
    Fiber.inv_le_materialReciprocalOnTorus hT.ne' (ε n) (hp n) (fun x => hm.trans_le (hl n x)) (hh n)
  have hcoB (v : Fiber.CellL2) : m * ‖v‖^2 ≤ (inner ℂ v (B v)).re := by
    rw [← F.inner_map_map v (B v), ← F.norm_map v]
    change m * ‖F v‖^2 ≤ (inner ℂ (F v) (F (F.symm
      (l2ReciprocalMultiplier r hr (inv_pos.mpr hM) hrl (F v))))).re
    rw [F.apply_symm_apply]
    simpa only [inv_inv] using l2ReciprocalMultiplier_quadratic_lower r hr
      (inv_pos.mpr hM) hrl hrh (F v)
  have hstrong (v : Fiber.CellL2) : Tendsto (fun n => A n v) atTop (𝓝 (B v)) := by
    have heq (n : ℕ) : A n = Fiber.conjugateReciprocal F (rn n) (hnmeas n) (inv_pos.mpr hM) (hnlow n) :=
      Fiber.cellMaterial_eq_conjugateReciprocal hT.ne' (ε n) (hp n) (inv_pos.mpr hM) (hnlow n)
    simp_rw [heq]
    exact (F.symm.continuous.tendsto _).comp
      (tendsto_l2ReciprocalMultiplier_of_l1 (inv_pos.mpr hM) hnmeas hr hnlow hrl hconv (F v))
  have hg := Fiber.eventually_noCellMode_on_compact (by positivity : 0 < 2 * Real.pi / T)
    A B hm hbound hco hcoB hstrong (Bloch.isCompact_momentumBox T) hZ hz hexcl
  filter_upwards [hg] with n hn z hz'
  exact realResolvent_of_noCellMode hT (ε n) hm (hl n) (hp n) (hz _ hz').ne' (fun k hk => hn k hk z hz')

private theorem reciprocal_l1_estimate {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} {m : ℝ} (hm : 0 < m) (hf : ∀ᵐ x ∂μ, m ≤ f x) (hg : ∀ᵐ x ∂μ, m ≤ g x) :
    eLpNorm ((fun x => (f x)⁻¹) - (fun x => (g x)⁻¹)) 1 μ ≤
      ENNReal.ofReal (m * m)⁻¹ * eLpNorm (f - g) 1 μ := by
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
  filter_upwards [hf, hg] with x hx hy
  have h₁ := hm.trans_le hx
  have h₂ := hm.trans_le hy
  change ‖(f x)⁻¹ - (g x)⁻¹‖ ≤ (m * m)⁻¹ * ‖f x - g x‖
  rw [show (f x)⁻¹ - (g x)⁻¹ = (f x * g x)⁻¹ * (g x - f x) by field_simp,
    norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos h₁ h₂).le), norm_sub_rev]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hm hm) (mul_le_mul hx hy hm.le h₁.le)) (norm_nonneg _)

/-- For uniformly positive, bounded dielectrics it suffices to approximate the
permittivity itself in L¹. The limiting permittivity may be discontinuous. -/
theorem eventually_realResolvent_of_cell_l1 {T : ℝ} (hT : 0 < T)
    (ε : ℕ → Space →ᵇ ℝ) (hp : ∀ n, Bloch.Periodic T (fun x => (ε n x : ℂ)))
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) (hl : ∀ n x, m ≤ ε n x) (hh : ∀ n x, ε n x ≤ M)
    (b : Bloch.BrillouinTorus → ℝ) (hb : AEMeasurable b volume)
    (hbl : ∀ᵐ q ∂volume, m ≤ b q) (hbh : ∀ᵐ q ∂volume, b q ≤ M)
    (hconv : Tendsto (fun n => eLpNorm
      ((fun q => (Fiber.materialOnTorus hT.ne' (ε n) (hp n) q).re) - b) 1 volume) atTop (𝓝 0))
    {Z : Set ℝ} (hZ : IsCompact Z) (hz : ∀ z ∈ Z, 0 < z)
    (hexcl : ∀ k ∈ Bloch.momentumBox T, ∀ z ∈ Z,
      Fiber.NoCellMode (2 * Real.pi / T) k (Fiber.conjugateReciprocal Fiber.cellFourier
        (fun q => (b q)⁻¹) hb.inv (inv_pos.mpr hM)
        ((hbl.and hbh).mono fun _ h => inv_anti₀ (hm.trans_le h.1) h.2)) (z : ℂ)) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ Z, RealResolvent (ε n) z := by
  apply eventually_realResolvent_of_reciprocal_l1 hT ε hp hm hM hl hh
    (fun q => (b q)⁻¹) hb.inv ((hbl.and hbh).mono fun _ h => inv_anti₀ (hm.trans_le h.1) h.2)
    (hbl.mono fun _ h => inv_anti₀ hm h) _ hZ hz hexcl
  have hl' (n : ℕ) : ∀ᵐ q ∂volume, m ≤ (Fiber.materialOnTorus hT.ne' (ε n) (hp n) q).re := by
    refine .of_forall fun q => ?_
    obtain ⟨x, rfl⟩ := Fiber.cellProjection_surjective hT.ne' q
    simpa only [Fiber.materialOnTorus_projection, Complex.ofReal_re] using hl n x
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => (0 : ℝ≥0∞)) tendsto_const_nhds
    (h := fun n => ENNReal.ofReal (m*m)⁻¹ * _) _ (fun _ => zero_le _) (fun n => reciprocal_l1_estimate hm (hl' n) hbl)
  simpa only [mul_zero] using (ENNReal.Tendsto.const_mul hconv (Or.inr ENNReal.ofReal_ne_top))

end Maxwell
