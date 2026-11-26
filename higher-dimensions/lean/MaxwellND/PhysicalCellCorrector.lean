import MaxwellND.PhysicalCorrector
import MaxwellND.Constitutive

/-! Physical multiplication and correctors in Fourier-cell coordinates. -/

noncomputable section
namespace MaxwellND.Cell

open MeasureTheory
open scoped BigOperators

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n : ℕ}

private def axisProject (i : Fin n) : ElectricMode n →L[ℂ] ElectricMode n :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n => ℂ) i).smulRight
    (WithLp.toLp 2 (Pi.single i (1 : ℂ)))

private theorem axisProject_apply (i j : Fin n) (v : ElectricMode n) :
    axisProject i v j = if i = j then v i else 0 := by
  change (v i) * ((Pi.single i (1 : ℂ) : Fin n → ℂ) j) = _
  by_cases h : i = j
  · subst j; simp
  · simp [h]

private def coordinatePart (i : Fin n) : Electric n →L[ℂ] Electric n :=
  let F := cellFourier n (Fin n)
  F.symm.toLinearIsometry.toContinuousLinearMap.comp
    (((axisProject i).compLpL 2 (volume : Measure (Torus n))).comp
      F.toLinearIsometry.toContinuousLinearMap)

private theorem coordinatePart_ae (i : Fin n) (u : Electric n) :
    ∀ᵐ x ∂volume, cellFourier n (Fin n) (coordinatePart i u) x =
      axisProject i (cellFourier n (Fin n) u x) := by
  let F := cellFourier n (Fin n)
  change ∀ᵐ x ∂volume, F (F.symm ((axisProject i).compLpL 2 volume (F u))) x =
    axisProject i (F u x)
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (axisProject i).coeFn_compLpL _

/-- Fourier conjugation of pointwise multiplication by a bounded diagonal dielectric. -/
def diagonalMaterial (a : Fin n → Torus n → ℝ) (ha : ∀ i, AEMeasurable (a i) volume)
    {M : ℝ} (hM : ∀ i, ∀ᵐ x ∂volume, |a i x| ≤ M) : Electric n →L[ℂ] Electric n :=
  ∑ i, (coordinatePart i).comp (scalarMaterial (a i) (ha i) (hM i))

private theorem torus_sum_ae {ι j : Type*} [Fintype j] (s : Finset ι) (f : ι → TorusField n j) :
    ∀ᵐ x ∂volume, (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz := Lp.coeFn_zero (EuclideanSpace ℂ j) 2 (volume : Measure (Torus n))
    simpa only [Finset.sum_empty, Pi.zero_apply] using hz
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with q h e
    rw [h, Pi.add_apply, e, Finset.sum_insert hi]

theorem diagonalMaterial_ae (a : Fin n → Torus n → ℝ) (ha : ∀ i, AEMeasurable (a i) volume)
    {M : ℝ} (hM : ∀ i, ∀ᵐ x ∂volume, |a i x| ≤ M) (u : Electric n) :
    ∀ᵐ x ∂volume, ∀ j, cellFourier n (Fin n) (diagonalMaterial a ha hM u) x j =
      (a j x : ℂ) * cellFourier n (Fin n) u x j := by
  let F := cellFourier n (Fin n)
  let w (i : Fin n) := scalarMaterial (a i) (ha i) (hM i) u
  have he : F (diagonalMaterial a ha hM u) = ∑ i, F (coordinatePart i (w i)) := by
    simp only [diagonalMaterial, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, map_sum, w]
  change ∀ᵐ x ∂volume, ∀ j, F (diagonalMaterial a ha hM u) x j = (a j x : ℂ) * F u x j
  rw [he]
  filter_upwards [torus_sum_ae Finset.univ (fun i => F (coordinatePart i (w i))),
    ae_all_iff.mpr (fun i => coordinatePart_ae i (w i)),
    ae_all_iff.mpr (fun i => scalarMaterial_ae (a i) (ha i) (hM i) u)] with x hsum hproj hmul j
  rw [hsum]
  change (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n => ℂ) j)
    (∑ i, F (coordinatePart i (w i)) x) = _
  rw [map_sum]
  change (∑ i, cellFourier n (Fin n) (coordinatePart i (w i)) x j) = _
  simp only [hproj, axisProject_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change F (w j) x j = _
  rw [show F (w j) x = _ from hmul j]
  rfl

open Filter
open scoped Topology

/-- Coordinate unit polarizations in a Fourier mode. -/
def modeAxis (j : Fin n) : ElectricMode n := WithLp.toLp 2 (Pi.single j (1 : ℂ))

@[simp] theorem modeAxis_apply (j l : Fin n) :
    modeAxis j l = (fastAxis j l : ℂ) := by
  by_cases h : l = j <;> simp [modeAxis, fastAxis, h]

private theorem single_mode_expansion (q : Lattice n) (v : ElectricMode n) :
    (lp.single 2 q v : Electric n) = ∑ i, v i • lp.single 2 q (modeAxis i) := by
  have h : v = ∑ i, v i • modeAxis i := by
    apply PiLp.ext
    intro j
    change v j = (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n => ℂ) j) (∑ i, v i • modeAxis i)
    rw [map_sum]
    change v j = ∑ i, v i * modeAxis i j
    rw [Finset.sum_eq_single j]
    · simp [fastAxis]
    · intro i _ hi
      simp [fastAxis, Ne.symm hi]
    · simp
  let L : ElectricMode n →ₗ[ℂ] Electric n :=
    lp.lsingle (𝕜 := ℂ) (E := fun _ : Lattice n => ElectricMode n) 2 q
  calc
    _ = L (∑ i, v i • modeAxis i) := congrArg L h
    _ = _ := by simp [L, map_sum, map_smul]

private theorem weighted_tendsto_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : ElectricMode n) (U : Fin n → ℕ → E)
    (hU : ∀ i, Tendsto (U i) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ i, v i • U i N) atTop (𝓝 0) := by
  simpa using tendsto_finset_sum Finset.univ
    (fun i _ => (hU i).const_smul (v i))

/-- To produce correctors for arbitrary electric polarizations of a single mode,
it suffices to construct them for each coordinate polarization. -/
theorem hasMovingCellCorrectors_of_axes {k : ℕ → Symbol.Wavevector n}
    {Aₙ : ℕ → Electric n →L[ℂ] Electric n} {A : Electric n →L[ℂ] Electric n}
    (h : ∀ (q : Lattice n) (e : Fin n),
      let w : Electric n := lp.single 2 q (modeAxis e)
      ∃ (G : ℕ → Electric n) (ψ : ℕ → Magnetic n) (C : ℕ → Electric n),
        (∀ N, Exterior (k N) (G N) 0) ∧ (∃ B : ℝ, ∀ N, ‖G N‖ ≤ B) ∧
        (∀ N, (∀ m, Alternating (ψ N m)) ∧ Codifferential (k N) (ψ N) (C N)) ∧
        Tendsto ψ atTop (𝓝 0) ∧ Tendsto (fun N => Aₙ N (w + G N) - A w - C N) atTop (𝓝 0)) :
    HasMovingCellCorrectors k Aₙ A := by
  intro q v
  dsimp
  choose G ψ C hG hbound hψ hsmall hlim using h q
  choose B hB using hbound
  let w (i : Fin n) : Electric n := lp.single 2 q (modeAxis i)
  let Gw (N : ℕ) := ∑ i, v i • G i N
  let ψw (N : ℕ) := ∑ i, v i • ψ i N
  let Cw (N : ℕ) := ∑ i, v i • C i N
  refine ⟨Gw, ψw, Cw, ?_, ⟨∑ i, ‖v i‖ * B i, ?_⟩, ?_, weighted_tendsto_zero v ψ hsmall, ?_⟩
  · intro N
    simpa [Gw] using exterior_sum (fun i => v i) (fun i => G i N)
      (fun _ => (0 : Magnetic n)) (fun i => hG i N)
  · intro N
    calc
      ‖Gw N‖ ≤ ∑ i, ‖v i • G i N‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hB i N) (norm_nonneg _)
  · intro N
    refine ⟨?_, codifferential_sum (fun i => v i) (fun i => ψ i N) (fun i => C i N)
      (fun i => (hψ i N).2)⟩
    intro m j l
    have hmode (a : Fin n × Fin n) :
        (ψw N) m a = ∑ i, v i * (ψ i N) m a := by
      unfold ψw
      simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply]
      change (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n × Fin n => ℂ) a)
        (∑ i, v i • (ψ i N) m) = _
      simp only [map_sum, map_smul, smul_eq_mul]
      rfl
    rw [hmode (l,j), hmode (j,l), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hψ i N).1 m j l, mul_neg]
  · have hh := weighted_tendsto_zero v (fun i N => Aₙ N (w i + G i N) - A (w i) - C i N) hlim
    have he (N : ℕ) :
        Aₙ N ((lp.single 2 q v : Electric n) + Gw N) - A (lp.single 2 q v) - Cw N =
          ∑ i, v i • (Aₙ N (w i + G i N) - A (w i) - C i N) := by
      simp only [single_mode_expansion q v, Gw, Cw, w, map_add, map_sum, map_smul,
        smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simpa only [he] using hh

section Assembling

variable {ι : Type*} [Fintype ι]

/-- Assemble the componentwise continuous data into one continuous Hilbert field. -/
def torusVector (F : ι → C(Torus n,ℂ)) : C(Torus n,EuclideanSpace ℂ ι) where
  toFun x := WithLp.toLp 2 (fun j => F j x)
  continuous_toFun := by
    exact (show Continuous (fun y : ι → ℂ => WithLp.toLp 2 y) from
      PiLp.continuous_toLp 2 (fun _ : ι => ℂ)).comp (continuous_pi fun j => (F j).continuous)

/-- The Fourier array of a continuous vector field on the cell. -/
def continuousCoefficients (F : ι → C(Torus n,ℂ)) : Coefficients n ι :=
  (cellFourier n ι).symm ((torusVector F).toLp 2 volume ℂ)

theorem continuousCoefficients_ae (F : ι → C(Torus n,ℂ)) :
    cellFourier n ι (continuousCoefficients F) =ᵐ[volume] torusVector F := by
  unfold continuousCoefficients
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume (torusVector F)

theorem continuousCoefficients_apply (F : ι → C(Torus n,ℂ)) (m : Lattice n) (j : ι) :
    continuousCoefficients F m j = UnitAddTorus.mFourierCoeff (F j) m := by
  unfold continuousCoefficients
  rw [cellFourier_symm_apply]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume (torusVector F)] with x hx
  change UnitAddTorus.mFourier (-m) x * ((torusVector F).toLp 2 volume ℂ) x j =
    UnitAddTorus.mFourier (-m) x * F j x
  rw [hx]
  rfl

/-- A pointwise upper bound uniform in all components also bounds the Fourier norm. -/
theorem norm_continuousCoefficients_le (F : ι → C(Torus n,ℂ))
    {M : ℝ} (hM : 0 ≤ M) (hF : ∀ j x, ‖F j x‖ ≤ M) :
    ‖continuousCoefficients F‖ ≤ Real.sqrt (Fintype.card ι) * M := by
  let G := cellFourier n ι (continuousCoefficients F)
  have hsq : ∫ x, ‖G x‖^2 ≤ (Fintype.card ι:ℝ) * M^2 := by
    have hL : Integrable (fun x => ‖G x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp G).1).mp (Lp.memLp G)
    have hU : Integrable (fun _ : Torus n => (Fintype.card ι:ℝ)*M^2) := integrable_const _
    rw [← show (∫ _ : Torus n, ((Fintype.card ι:ℝ) * M^2)) =
      (Fintype.card ι:ℝ) * M^2 by simp]
    apply integral_mono_ae hL hU
    filter_upwards [continuousCoefficients_ae F] with x hx
    change ‖G x‖ ^ 2 ≤ _
    rw [show G x = torusVector F x from hx, PiLp.norm_sq_eq_of_L2]
    have hb (j : ι) : ‖torusVector F x j‖ ^ 2 ≤ M ^ 2 := by
      change ‖F j x‖ ^ 2 ≤ M ^ 2
      exact pow_le_pow_left₀ (norm_nonneg _) (hF j x) _
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hb j)
  have h₂ : ‖continuousCoefficients F‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι) * M) ^ 2 := by
    rw [← (cellFourier n ι).norm_map, cellTorus_norm_sq, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM)).mp h₂

end Assembling

end MaxwellND.Cell
