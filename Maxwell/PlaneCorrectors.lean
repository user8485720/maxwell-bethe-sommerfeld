import Maxwell.PlaneTests
import Maxwell.CellCorrectors
import Maxwell.CellMaterial

/-! # Oscillatory physical material correctors tested against Bloch plane waves -/

noncomputable section
namespace Maxwell.Fiber

open Filter MeasureTheory
open scoped BoundedContinuousFunction ContDiff Topology

set_option maxHeartbeats 800000

local instance planeCorrectorMeasureSpaceUnitAddCircle : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

/-- The Cartesian unit vector as a complex Fourier polarization. -/
def axisPolarization (i : Axis) : Polarization := WithLp.toLp 2 (Pi.single i 1)

@[simp] theorem axisPolarization_apply (i j : Axis) :
    axisPolarization i j = if j = i then 1 else 0 := by
  simp [axisPolarization]

/-- Physical periodic potentials and residual for the three coordinate
constitutive tests. All bounds refer to the already scaled physical fields. -/
structure PhysicalPlaneCorrectors (T : ℝ)
    (ε : ℕ → Bloch.Space →ᵇ ℝ) (lam : Axis → Bloch.Space →ᵇ ℝ) where
  Q : ℕ → Axis → Bloch.ScalarField
  Ψ : ℕ → Axis → Bloch.VectorField
  r : ℕ → Axis → Bloch.VectorField
  Q_periodic : ∀ L i, Bloch.Periodic T (Q L i)
  Q_smooth : ∀ L i, ContDiff ℝ 3 (Q L i)
  Ψ_periodic : ∀ L i j, Bloch.Periodic T (Ψ L i j)
  Ψ_smooth : ∀ L i j, ContDiff ℝ 2 (Ψ L i j)
  r_periodic : ∀ L i j, Bloch.Periodic T (r L i j)
  r_continuous : ∀ L i j, Continuous (r L i j)
  η : ℕ → ℝ
  η_tendsto : Tendsto η atTop (𝓝 0)
  Q_bound : ∀ L i x, ‖Q L i x‖ ≤ η L
  Ψ_bound : ∀ L i j x, ‖Ψ L i j x‖ ≤ η L
  r_bound : ∀ L i j x, ‖r L i j x‖ ≤ η L
  B : ℝ
  grad_bound : ∀ L i j x, ‖Bloch.partialD j (Q L i) x‖ ≤ B
  constitutive : ∀ L i j x,
    (ε L x : ℂ) * (axisPolarization i j + Bloch.partialD j (Q L i) x) =
      (lam j x : ℂ) * axisPolarization i j + Bloch.curl (Ψ L i) j x + r L i j x

private theorem add_periodic {T : ℝ} {f g : Bloch.ScalarField}
    (hf : Bloch.Periodic T f) (hg : Bloch.Periodic T g) : Bloch.Periodic T (f + g) :=
  fun n x => by simp only [Pi.add_apply, hf n x, hg n x]

private theorem sub_periodic {T : ℝ} {f g : Bloch.ScalarField}
    (hf : Bloch.Periodic T f) (hg : Bloch.Periodic T g) : Bloch.Periodic T (f - g) :=
  fun n x => by simp only [Pi.sub_apply, hf n x, hg n x]

private theorem mul_periodic {T : ℝ} {f g : Bloch.ScalarField}
    (hf : Bloch.Periodic T f) (hg : Bloch.Periodic T g) : Bloch.Periodic T (f * g) :=
  fun n x => by simp only [Pi.mul_apply, hf n x, hg n x]

private theorem coefficients_add {T : ℝ} (hT : T ≠ 0) {F G : Bloch.VectorField}
    (hp : ∀ j, Bloch.Periodic T (F j)) (hc : ∀ j, Continuous (F j))
    (hGp : ∀ j, Bloch.Periodic T (G j)) (hGc : ∀ j, Continuous (G j)) :
    cellCoefficients (F := F + G) hT (fun j => add_periodic (hp j) (hGp j))
      (fun j => (hc j).add (hGc j)) = cellCoefficients hT hp hc + cellCoefficients hT hGp hGc := by
  unfold cellCoefficients
  rw [← map_add]
  congr 1
  apply Lp.ext
  filter_upwards [cellVector_ae hT (fun j => add_periodic (hp j) (hGp j))
    (fun j => (hc j).add (hGc j)), cellVector_ae hT hp hc, cellVector_ae hT hGp hGc,
    Lp.coeFn_add (cellVector hT hp hc) (cellVector hT hGp hGc)] with q hsum hF hG h
  change (cellVector hT hp hc + cellVector hT hGp hGc) q =
    cellVector hT hp hc q + cellVector hT hGp hGc q at h
  rw [hsum, h, hF, hG]
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  apply PiLp.ext
  intro j
  simp only [PiLp.add_apply, descendCell_projection, Pi.add_apply]

private theorem coefficients_sub {T : ℝ} (hT : T ≠ 0) {F G : Bloch.VectorField}
    (hp : ∀ j, Bloch.Periodic T (F j)) (hc : ∀ j, Continuous (F j))
    (hGp : ∀ j, Bloch.Periodic T (G j)) (hGc : ∀ j, Continuous (G j)) :
    cellCoefficients (F := F - G) hT (fun j => sub_periodic (hp j) (hGp j))
      (fun j => (hc j).sub (hGc j)) = cellCoefficients hT hp hc - cellCoefficients hT hGp hGc := by
  unfold cellCoefficients
  rw [← map_sub]
  congr 1
  apply Lp.ext
  filter_upwards [cellVector_ae hT (fun j => sub_periodic (hp j) (hGp j))
    (fun j => (hc j).sub (hGc j)), cellVector_ae hT hp hc, cellVector_ae hT hGp hGc,
    Lp.coeFn_sub (cellVector hT hp hc) (cellVector hT hGp hGc)] with q hsub hF hG h
  change (cellVector hT hp hc - cellVector hT hGp hGc) q =
    cellVector hT hp hc q - cellVector hT hGp hGc q at h
  rw [hsub, h, hF, hG]
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  apply PiLp.ext
  intro j
  simp only [PiLp.sub_apply, descendCell_projection, Pi.sub_apply]

/-- Fourier coefficients of a plane polarized by a diagonal physical material. -/
def planeDiagonalCoefficients {T : ℝ} (hT : T ≠ 0) (lam : Axis → Bloch.Space →ᵇ ℝ)
    (hlamp : ∀ j, Bloch.Periodic T (fun x => (lam j x : ℂ))) (n : Lattice) (v : Polarization) :
    CellL2 :=
  cellCoefficients (F := fun j x => (lam j x : ℂ) * planeVector T n v j x) hT
    (fun j => mul_periodic (hlamp j) (planeVector_periodic hT n v j))
    (fun j => (Complex.continuous_ofReal.comp (lam j).continuous).mul
      (planeVector_contDiff T n v j (r := 0)).continuous)

private theorem covD_product (k : Wave) (j : Axis) {χ f : Bloch.ScalarField}
    (hχ : Differentiable ℝ χ) (hf : Differentiable ℝ f) (x : Bloch.Space) :
    Bloch.covD k j (χ * f) x =
      χ x * Bloch.partialD j f x + Bloch.covD k j χ x * f x := by
  have h := ((hχ x).hasFDerivAt.mul (hf x).hasFDerivAt).fderiv
  simp only [Bloch.covD, Bloch.partialD, h, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.mul_apply]
  ring

private theorem curlWith_apply_cyclic (D : Axis → Bloch.ScalarField → Bloch.ScalarField)
    (F : Bloch.VectorField) (j : Axis) (x : Bloch.Space) :
    Bloch.curlWith D F j x = D (j + 1) (F (j + 2)) x - D (j + 2) (F (j + 1)) x := by
  fin_cases j <;> rfl

private theorem covCurl_product (k : Wave) {χ : Bloch.ScalarField} {F : Bloch.VectorField}
    (hχ : Differentiable ℝ χ) (hF : ∀ j, Differentiable ℝ (F j)) (j : Axis) (x : Bloch.Space) :
    Bloch.covCurl k (fun j => χ * F j) j x = χ x * Bloch.curl F j x +
      (Bloch.covD k (j + 1) χ x * F (j + 2) x -
        Bloch.covD k (j + 2) χ x * F (j + 1) x) := by
  change Bloch.curlWith (Bloch.covD k) (fun j => χ * F j) j x =
    χ x * Bloch.curlWith Bloch.partialD F j x + _
  rw [curlWith_apply_cyclic, curlWith_apply_cyclic,
    covD_product k (j + 1) hχ (hF (j + 2)),
    covD_product k (j + 2) hχ (hF (j + 1))]
  ring

private theorem covD_plane_bound (T : ℝ) (n : Lattice) (k : Wave) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j x, ‖Bloch.covD k j (planeScalar T n) x‖ ≤ K := by
  let p := wave (2 * Real.pi / T) 0 n
  let b (j : Axis) := Complex.I * ((p j + k j : ℝ) : ℂ)
  refine ⟨∑ j, ‖b j‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), fun j x => ?_⟩
  have he : Bloch.covD k j (planeScalar T n) x = b j * planeScalar T n x := by
    simp only [Bloch.covD, partialD_planeScalar, b, p, Complex.ofReal_add]
    ring
  rw [he, norm_mul, norm_planeScalar, mul_one]
  exact Finset.single_le_sum (fun i _ => norm_nonneg (b i)) (Finset.mem_univ j)

private theorem small_cellCoefficients {T : ℝ} (hT : T ≠ 0) (F : ℕ → Bloch.VectorField)
    (hp : ∀ L j, Bloch.Periodic T (F L j)) (hc : ∀ L j, Continuous (F L j))
    {s : ℕ → ℝ} (h₀ : Tendsto s atTop (𝓝 0)) (hB : ∀ L j x, ‖F L j x‖ ≤ s L) :
    Tendsto (fun L => cellCoefficients hT (hp L) (hc L)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  apply squeeze_zero (fun _ => norm_nonneg _) (fun L => cellCoefficients_norm_le hT _ _ (hB L))
  simpa only [mul_zero] using h₀.const_mul (Real.sqrt 3)

private theorem coordinate_plane_corrector {T : ℝ} (hT : 0 < T) (k : Wave)
    (ε : ℕ → Bloch.Space →ᵇ ℝ) (hp : ∀ L, Bloch.Periodic T (fun x => (ε L x : ℂ)))
    (lam : Axis → Bloch.Space →ᵇ ℝ) (hlamp : ∀ j, Bloch.Periodic T (fun x => (lam j x : ℂ)))
    (A : CellL2 →L[ℂ] CellL2) (n : Lattice) (i : Axis)
    (hA : A (lp.single 2 n (axisPolarization i)) =
      planeDiagonalCoefficients hT.ne' lam hlamp n (axisPolarization i))
    {M : ℝ} (hM : ∀ L x, ‖ε L x‖ ≤ M) (p : PhysicalPlaneCorrectors T ε lam) :
    let w : CellL2 := lp.single 2 n (axisPolarization i)
    ∃ G ψ C : ℕ → CellL2,
      (∀ L, CellCurl (2 * Real.pi / T) k (G L) 0) ∧ (∃ B : ℝ, ∀ L, ‖G L‖ ≤ B) ∧
      (∀ L, CellCurl (2 * Real.pi / T) k (ψ L) (C L)) ∧ Tendsto ψ atTop (𝓝 0) ∧
      Tendsto (fun L => cellMaterial hT.ne' (ε L) (hp L) (w + G L) - A w - C L)
        atTop (𝓝 0) := by
  classical
  let v := axisPolarization i
  let w : CellL2 := lp.single 2 n v
  let χ := planeScalar T n
  have hχp : Bloch.Periodic T χ := planeScalar_periodic hT.ne' n
  have hχs {r : WithTop ℕ∞} : ContDiff ℝ r χ := planeScalar_contDiff T n
  have hχd : Differentiable ℝ χ := (hχs (r := 1)).differentiable (by norm_num)
  let U := planeVector T n v
  have hUp : ∀ j, Bloch.Periodic T (U j) := planeVector_periodic hT.ne' n v
  have hUc : ∀ j, Continuous (U j) := fun j => (planeVector_contDiff T n v j (r := 0)).continuous
  let S (L : ℕ) := Bloch.covGrad k (χ * p.Q L i)
  have hQp (L : ℕ) := mul_periodic hχp (p.Q_periodic L i)
  have hQs (L : ℕ) := hχs.mul (p.Q_smooth L i)
  have hSp (L : ℕ) := periodic_covGrad (hQp L) k
  have hSc (L : ℕ) (j : Axis) := (contDiff_covGrad (hQs L) k j).continuous
  let P (L : ℕ) : Bloch.VectorField := fun j => χ * p.Ψ L i j
  have hPp (L : ℕ) (j : Axis) := mul_periodic hχp (p.Ψ_periodic L i j)
  have hPs (L : ℕ) (j : Axis) := hχs.mul (p.Ψ_smooth L i j)
  have hPc (L : ℕ) (j : Axis) := (hPs L j).continuous
  let V (L : ℕ) := Bloch.covCurl k (P L)
  have hVp (L : ℕ) := Bloch.periodic_covCurl (hPp L) k
  have hVc (L : ℕ) (j : Axis) := (Bloch.contDiff_covCurl k (hPs L) j).continuous
  let D : Bloch.VectorField := fun j x => (lam j x : ℂ) * U j x
  have hDp (j : Axis) := mul_periodic (hlamp j) (hUp j)
  have hDc (j : Axis) := (Complex.continuous_ofReal.comp (lam j).continuous).mul (hUc j)
  let W (L : ℕ) : Bloch.VectorField := fun j x => (ε L x : ℂ) * (U j x + S L j x)
  have hSumP (L : ℕ) (j : Axis) := add_periodic (hUp j) (hSp L j)
  have hSumC (L : ℕ) (j : Axis) := (hUc j).add (hSc L j)
  have hWp (L : ℕ) (j : Axis) := mul_periodic (hp L) (hSumP L j)
  have hWc (L : ℕ) (j : Axis) := (Complex.continuous_ofReal.comp (ε L).continuous).mul (hSumC L j)
  let R (L : ℕ) := W L - D - V L
  have hRp (L : ℕ) (j : Axis) := sub_periodic (sub_periodic (hWp L j) (hDp j)) (hVp L j)
  have hRc (L : ℕ) (j : Axis) := ((hWc L j).sub (hDc j)).sub (hVc L j)
  let G (L : ℕ) := cellCoefficients hT.ne' (hSp L) (hSc L)
  let ψ (L : ℕ) := cellCoefficients hT.ne' (hPp L) (hPc L)
  let C (L : ℕ) := cellCoefficients hT.ne' (hVp L) (hVc L)
  have hψ' (L : ℕ) (j : Axis) (x : Bloch.Space) : ‖P L j x‖ ≤ p.η L := by
    change ‖χ x * p.Ψ L i j x‖ ≤ _
    rw [norm_mul, norm_planeScalar, one_mul]
    exact p.Ψ_bound L i j x
  have hψ0 := small_cellCoefficients hT.ne' P hPp hPc p.η_tendsto hψ'
  obtain ⟨K, hK₀, hK⟩ := covD_plane_bound T n k
  have hη₀ (L : ℕ) : 0 ≤ p.η L := (norm_nonneg _).trans (p.Q_bound L i 0)
  obtain ⟨Bη, hBη⟩ := (Metric.isBounded_range_of_tendsto p.η p.η_tendsto).exists_norm_le
  have hη (L : ℕ) : p.η L ≤ Bη := by
    have h := hBη (p.η L) ⟨L, rfl⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hη₀ L)] using h
  have hG' (L : ℕ) (j : Axis) (x : Bloch.Space) : ‖S L j x‖ ≤ p.B + K * Bη := by
    have hQd := (p.Q_smooth L i).differentiable (by norm_num)
    change ‖Bloch.covD k j (χ * p.Q L i) x‖ ≤ _
    rw [covD_product k j hχd hQd]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_planeScalar, one_mul]
      exact p.grad_bound L i j x
    · rw [norm_mul]
      exact mul_le_mul (hK j x) ((p.Q_bound L i x).trans (hη L)) (norm_nonneg _) hK₀
  refine ⟨G, ψ, C, fun L => cellCurl_covGrad hT.ne' (hQp L) (hQs L) k,
    ⟨Real.sqrt 3 * (p.B + K * Bη), fun L => cellCoefficients_norm_le hT.ne' _ _ (hG' L)⟩,
    fun L => cellCurl_covCurl hT.ne' (hPp L) (hPs L) k, hψ0, ?_⟩
  have hres (L : ℕ) (j : Axis) (x : Bloch.Space) :
      R L j x = χ x * p.r L i j x + (ε L x : ℂ) * (Bloch.covD k j χ x * p.Q L i x) -
        (Bloch.covD k (j + 1) χ x * p.Ψ L i (j + 2) x -
          Bloch.covD k (j + 2) χ x * p.Ψ L i (j + 1) x) := by
    change (ε L x : ℂ) * (χ x * v j + Bloch.covD k j (χ * p.Q L i) x) -
      (lam j x : ℂ) * (χ x * v j) - Bloch.covCurl k (P L) j x = _
    rw [covD_product k j hχd ((p.Q_smooth L i).differentiable (by norm_num)),
      covCurl_product k hχd (fun j => (p.Ψ_smooth L i j).differentiable (by norm_num))]
    have hh : (ε L x : ℂ) * (v j + Bloch.partialD j (p.Q L i) x) =
        (lam j x : ℂ) * v j + Bloch.curl (p.Ψ L i) j x + p.r L i j x :=
      p.constitutive L i j x
    calc
      _ = χ x * ((ε L x : ℂ) * (v j + Bloch.partialD j (p.Q L i) x) -
          (lam j x : ℂ) * v j - Bloch.curl (p.Ψ L i) j x) +
          (ε L x : ℂ) * (Bloch.covD k j χ x * p.Q L i x) -
          (Bloch.covD k (j + 1) χ x * p.Ψ L i (j + 2) x -
            Bloch.covD k (j + 2) χ x * p.Ψ L i (j + 1) x) := by ring
      _ = _ := by rw [hh]; ring
  have hE (L : ℕ) (x : Bloch.Space) : ‖(ε L x : ℂ)‖ ≤ M := by
    rw [Complex.norm_real]
    exact hM L x
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hR (L : ℕ) (j : Axis) (x : Bloch.Space) :
      ‖R L j x‖ ≤ (1 + M * K + 2 * K) * p.η L := by
    have hmulQ : ‖Bloch.covD k j χ x * p.Q L i x‖ ≤ K * p.η L := by
      rw [norm_mul]
      exact mul_le_mul (hK j x) (p.Q_bound L i x) (norm_nonneg _) hK₀
    have hmulP (a b : Axis) : ‖Bloch.covD k a χ x * p.Ψ L i b x‖ ≤ K * p.η L := by
      rw [norm_mul]
      exact mul_le_mul (hK a x) (p.Ψ_bound L i b x) (norm_nonneg _) hK₀
    rw [hres]
    calc
      _ ≤ (p.η L + M * (K * p.η L)) + (K * p.η L + K * p.η L) := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
          ((norm_sub_le _ _).trans (add_le_add (hmulP _ _) (hmulP _ _))))
        · rw [norm_mul, norm_planeScalar, one_mul]
          exact p.r_bound L i j x
        · rw [norm_mul]
          exact mul_le_mul (hE L x) hmulQ (norm_nonneg _) hM₀
      _ = _ := by ring
  have hsmall : Tendsto (fun L => cellCoefficients hT.ne' (hRp L) (hRc L)) atTop (𝓝 0) :=
    small_cellCoefficients hT.ne' R hRp hRc
      (by simpa only [mul_zero] using p.η_tendsto.const_mul (1 + M * K + 2 * K)) hR
  have hW (L : ℕ) : cellMaterial hT.ne' (ε L) (hp L) (w + G L) =
      cellCoefficients hT.ne' (hWp L) (hWc L) := by
    have he : w + G L = cellCoefficients hT.ne' (hSumP L) (hSumC L) := by
      rw [coefficients_add hT.ne' hUp hUc (hSp L) (hSc L), cellCoefficients_planeVector]
    rw [he]
    exact cellMaterial_cellVector hT.ne' (ε L) (hp L) (hSumP L) (hSumC L)
  change Tendsto (fun L => cellMaterial hT.ne' (ε L) (hp L) (w + G L) - A w - C L) atTop (𝓝 0)
  have hRcoeff (L : ℕ) : cellCoefficients hT.ne' (hRp L) (hRc L) =
      cellMaterial hT.ne' (ε L) (hp L) (w + G L) - A w - C L := by
    rw [hW, show A w = planeDiagonalCoefficients hT.ne' lam hlamp n v from hA]
    have houter := coefficients_sub hT.ne'
      (fun j => sub_periodic (hWp L j) (hDp j))
      (fun j => (hWc L j).sub (hDc j)) (hVp L) (hVc L)
    rw [coefficients_sub hT.ne' (hWp L) (hWc L) hDp hDc] at houter
    exact houter
  simpa only [hRcoeff] using hsmall

private theorem cellCurl_finset_sum {a : ℝ} {k : Wave} {I : Type*} (s : Finset I)
    (u c : I → CellL2) (h : ∀ j ∈ s, CellCurl a k (u j) (c j)) :
    CellCurl a k (∑ j ∈ s, u j) (∑ j ∈ s, c j) := by
  intro n
  change ((curlL (wave a k n)).comp (modeL n)) (∑ j ∈ s, u j) =
    modeL n (∑ j ∈ s, c j)
  simp only [map_sum, ContinuousLinearMap.comp_apply]
  exact Finset.sum_congr rfl fun j hj => h j hj n

private theorem single_axis_sum (n : Lattice) (v : Polarization) :
    (∑ i : Axis, v i • (lp.single 2 n (axisPolarization i) : CellL2)) = lp.single 2 n v := by
  classical
  let L := lp.singleContinuousLinearMap ℂ (fun _ : Lattice => Polarization) 2 n
  have h : (∑ i : Axis, v i • axisPolarization i) = v := by
    apply PiLp.ext
    intro j
    let P : Polarization →L[ℂ] ℂ := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Axis => ℂ) j
    change P (∑ i, v i • axisPolarization i) = P v
    rw [map_sum]
    simp only [map_smul]
    change (∑ i : Axis, v i * axisPolarization i j) = v j
    simp [axisPolarization_apply, mul_ite]
  change (∑ i : Axis, v i • L (axisPolarization i)) = L v
  simp_rw [← map_smul]
  rw [← map_sum, h]

private theorem tendsto_axis_sum_zero (v : Polarization) (f : Axis → ℕ → CellL2)
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun L => ∑ i, v i • f i L) atTop (𝓝 0) := by
  simpa only [Fin.sum_univ_three, smul_zero, add_zero] using
    (((hf 0).const_smul (v 0)).add ((hf 1).const_smul (v 1))).add
      ((hf 2).const_smul (v 2))

/-- The physical constitutive correctors produce curl-free electric corrections
and vanishing vector potentials for every single Fourier mode. The fixed
Bloch and Fourier derivatives only multiply the vanishing physical potentials. -/
theorem hasCellCorrectors_of_planeCorrectors {T : ℝ} (hT : 0 < T) (k : Wave)
    (ε : ℕ → Bloch.Space →ᵇ ℝ) (hp : ∀ L, Bloch.Periodic T (fun x => (ε L x : ℂ)))
    (lam : Axis → Bloch.Space →ᵇ ℝ) (hlamp : ∀ j, Bloch.Periodic T (fun x => (lam j x : ℂ)))
    (A : CellL2 →L[ℂ] CellL2)
    (hA : ∀ n i, A (lp.single 2 n (axisPolarization i)) =
      planeDiagonalCoefficients hT.ne' lam hlamp n (axisPolarization i))
    {M : ℝ} (hM : ∀ L x, ‖ε L x‖ ≤ M) (p : PhysicalPlaneCorrectors T ε lam) :
    HasCellCorrectors (2 * Real.pi / T) k (fun L => cellMaterial hT.ne' (ε L) (hp L)) A := by
  classical
  intro n v
  let w (i : Axis) : CellL2 := lp.single 2 n (axisPolarization i)
  let Aₙ L := cellMaterial hT.ne' (ε L) (hp L)
  choose G ψ C hG hGB hψ hψ0 hres using fun i =>
    coordinate_plane_corrector hT k ε hp lam hlamp A n i (hA n i) hM p
  choose B hB using hGB
  let Gv L := ∑ i, v i • G i L
  let ψv L := ∑ i, v i • ψ i L
  let Cv L := ∑ i, v i • C i L
  have hGv (L : ℕ) : CellCurl (2 * Real.pi / T) k (Gv L) 0 := by
    simpa only [smul_zero, Finset.sum_const_zero] using
      cellCurl_finset_sum Finset.univ (fun i => v i • G i L) (fun i => v i • (0 : CellL2))
        (fun i _ => (hG i L).smul (v i))
  have hψv (L : ℕ) : CellCurl (2 * Real.pi / T) k (ψv L) (Cv L) :=
    cellCurl_finset_sum Finset.univ _ _ (fun i _ => (hψ i L).smul (v i))
  have hψv0 : Tendsto ψv atTop (𝓝 0) := tendsto_axis_sum_zero v ψ hψ0
  refine ⟨Gv, ψv, Cv, hGv, ⟨∑ i, ‖v i‖ * B i, fun L => ?_⟩, hψv, hψv0, ?_⟩
  · exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hB i L) (norm_nonneg _))
  · let r (i : Axis) (L : ℕ) := Aₙ L (w i + G i L) - A (w i) - C i L
    have hr0 (i : Axis) : Tendsto (r i) atTop (𝓝 0) := hres i
    have hsum : (∑ i, v i • w i) = lp.single 2 n v := single_axis_sum n v
    have he (L : ℕ) : Aₙ L (lp.single 2 n v + Gv L) - A (lp.single 2 n v) - Cv L =
        ∑ i, v i • r i L := by
      rw [← hsum]
      simp only [Gv, Cv, r, smul_sub, ← map_smul]
      rw [← Finset.sum_add_distrib]
      simp only [smul_add, map_sum, Finset.sum_sub_distrib]
    exact (tendsto_axis_sum_zero v r hr0).congr' (Eventually.of_forall fun L => (he L).symm)

end Maxwell.Fiber
