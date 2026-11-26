import Maxwell.Bloch

/-! # Physical Floquet periodization on compactly supported tests -/
noncomputable section
namespace Maxwell.Bloch
open Set Filter Topology
open scoped ContDiff

/-- Only finitely many lattice translates of a compact set meet the unit ball about x. -/
theorem finite_nearby_cells {T : ℝ} (hT : 0 < T) (x : Space) {C : Set Space}
    (hC : IsCompact C) :
    ∃ s : Finset Lattice, ∀ y ∈ Metric.ball x 1, ∀ n : Lattice,
      y - latticeVector T n ∈ C → n ∈ s := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hC.isBounded
  let N : ℤ := ⌈(1 + ‖x‖ + B) / T⌉
  refine ⟨Finset.Icc (fun _ => -N) (fun _ => N), ?_⟩
  intro y hy n hn
  have hy' : ‖y - x‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hle : ‖y‖ ≤ 1 + ‖x‖ := calc
    ‖y‖ = ‖(y-x)+x‖ := by rw [sub_add_cancel]
    _ ≤ ‖y-x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ _ := by linarith
  have hq : ‖latticeVector T n‖ ≤ 1 + ‖x‖ + B := calc
    _ = ‖y - (y - latticeVector T n)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖y‖ + ‖y - latticeVector T n‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add hle (hB _ hn)
  have coord (j : Axis) : -(N : ℝ) ≤ (n j : ℝ) ∧ (n j : ℝ) ≤ N := by
    have hh := (norm_le_pi_norm (latticeVector T n) j).trans hq
    change ‖T * (n j : ℝ)‖ ≤ _ at hh
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hT, mul_comm] at hh
    have habs : |(n j : ℝ)| ≤ (N : ℝ) :=
      ((le_div_iff₀ hT).2 hh).trans (Int.le_ceil _)
    exact abs_le.mp habs
  exact Finset.mem_Icc.mpr ⟨fun j => by exact_mod_cast (coord j).1,
    fun j => by exact_mod_cast (coord j).2⟩

/-- A periodic material factor passes pointwise through the full Floquet sum. -/
theorem floquetSeries_periodic_mul (T : ℝ) (k : Space) {b : ScalarField} (hb : Periodic T b)
    (f : ScalarField) : floquetSeries T k (b * f) = b * floquetSeries T k f := by
  funext x
  change (∑' n : Lattice, phase k (latticeVector T n) * (b (x-latticeVector T n) * f (x-latticeVector T n))) =
    b x * ∑' n : Lattice, phase k (latticeVector T n) * f (x-latticeVector T n)
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have h := hb n (x-latticeVector T n)
  rw [sub_add_cancel] at h
  rw [←h]
  ring


private theorem translate_zero_near {T : ℝ} (k : Space) {f : ScalarField} {x : Space}
    {S : Finset Lattice} (hS : ∀ y ∈ Metric.ball x 1, ∀ n, y - latticeVector T n ∈ tsupport f → n ∈ S)
    {n : Lattice} (hn : n ∉ S) : (fun y => phase k (latticeVector T n) *
    f (y - latticeVector T n)) =ᶠ[𝓝 x] 0 := by
  filter_upwards [Metric.ball_mem_nhds x (zero_lt_one : (0:ℝ)<1)] with y hy
  change _ = 0
  have hout : y - latticeVector T n ∉ tsupport f := fun h => hn (hS y hy n h)
  rw [image_eq_zero_of_notMem_tsupport hout, mul_zero]

private theorem sum_near {T : ℝ} (k : Space) {f : ScalarField} {x : Space}
    {S : Finset Lattice} (hS : ∀ y ∈ Metric.ball x 1, ∀ n, y - latticeVector T n ∈ tsupport f → n ∈ S) :
    floquetSeries T k f =ᶠ[𝓝 x]
      (fun y => ∑ n ∈ S, phase k (latticeVector T n) * f (y-latticeVector T n)) := by
  filter_upwards [Metric.ball_mem_nhds x (zero_lt_one : (0:ℝ)<1)] with y hy
  apply tsum_eq_sum
  intro n hn
  have hout : y - latticeVector T n ∉ tsupport f := fun h => hn (hS y hy n h)
  rw [image_eq_zero_of_notMem_tsupport hout, mul_zero]

/-- Compactly supported smooth physical tests give smooth quasiperiodic sums. -/
theorem contDiff_floquetSeries {T : ℝ} (hT : 0 < T) (k : Space) {f : ScalarField}
    {d : WithTop ℕ∞} (hf : ContDiff ℝ d f) (hc : HasCompactSupport f) :
    ContDiff ℝ d (floquetSeries T k f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨S, hS⟩ := finite_nearby_cells hT x hc
  apply ContDiffAt.congr_of_eventuallyEq _ (sum_near k hS)
  apply ContDiff.contDiffAt
  exact ContDiff.sum fun n _ => contDiff_const.mul (hf.comp (contDiff_id.sub contDiff_const))

/-- A physical weak-operator core calculation: differentiation commutes with
Floquet periodization for compactly supported differentiable scalar fields. -/
theorem partialD_floquetSeries {T : ℝ} (hT : 0 < T) (k : Space) {f : ScalarField}
    (hf : Differentiable ℝ f) (hc : HasCompactSupport f) (j : Axis) :
    partialD j (floquetSeries T k f) = floquetSeries T k (partialD j f) := by
  funext x
  obtain ⟨S, hS⟩ := finite_nearby_cells hT x hc
  let A (n : Lattice) (y : Space) := phase k (latticeVector T n) * f (y - latticeVector T n)
  have hdiff (n : Lattice) : DifferentiableAt ℝ (A n) x :=
    ((differentiableAt_comp_sub (latticeVector T n)).2 (hf _)).const_mul _
  have hpartial (n : Lattice) : (fderiv ℝ (A n) x) (axisVector j) =
      phase k (latticeVector T n) * partialD j f (x-latticeVector T n) := by
    dsimp [A]
    rw [fderiv_const_mul ((differentiableAt_comp_sub (latticeVector T n)).2 (hf _)),
      fderiv_comp_sub]
    rfl
  change (fderiv ℝ (floquetSeries T k f) x) (axisVector j) = ∑' n : Lattice, _
  rw [(sum_near k hS).fderiv_eq (𝕜 := ℝ)]
  change (fderiv ℝ (fun y => ∑ n ∈ S, A n y) x) (axisVector j) = _
  rw [fderiv_fun_sum (fun n _ => hdiff n), ContinuousLinearMap.sum_apply]
  simp_rw [hpartial]
  symm
  apply tsum_eq_sum
  intro n hn
  rw [← hpartial]
  have h := (translate_zero_near k hS hn).fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (A n) x = fderiv ℝ (fun _ : Space => (0:ℂ)) x at h
  rw [h, fderiv_fun_const]
  rfl


theorem summable_floquet_test {T : ℝ} (hT : 0 < T) (k x : Space) {f : ScalarField}
    (hc : HasCompactSupport f) :
    Summable (fun n : Lattice => phase k (latticeVector T n) * f (x-latticeVector T n)) := by
  obtain ⟨S, hS⟩ := finite_nearby_cells hT x hc
  apply summable_of_ne_finset_zero (s := S)
  intro n hn
  exact (translate_zero_near k hS hn).eq_of_nhds

theorem floquetSeries_sub {T : ℝ} (hT : 0 < T) (k : Space) {f g : ScalarField}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    floquetSeries T k (f-g) = floquetSeries T k f - floquetSeries T k g := by
  funext x
  simp only [floquetSeries, Pi.sub_apply, mul_sub]
  exact (summable_floquet_test hT k x hf).tsum_sub (summable_floquet_test hT k x hg)

/-- The full vector curl, before imposing the divergence constraint, is
intertwined by physical periodization on compactly supported differentiable tests. -/
theorem curl_floquetSeries {T : ℝ} (hT : 0 < T) (k : Space) (F : VectorField)
    (hf : ∀ i, Differentiable ℝ (F i)) (hc : ∀ i, HasCompactSupport (F i)) :
    curl (fun i => floquetSeries T k (F i)) = fun i => floquetSeries T k (curl F i) := by
  have hpart (i j : Axis) : HasCompactSupport (partialD j (F i)) := (hc i).fderiv_apply (𝕜 := ℝ) _
  funext i
  fin_cases i <;> simp [curl, curlWith, partialD_floquetSeries hT k (hf _) (hc _),
    floquetSeries_sub hT k (hpart _ _) (hpart _ _)]


/-- Compactly supported C² fields intertwine the variable-coefficient
magnetic differential expression itself, for each physical quasimomentum. -/
theorem curl_mul_curl_floquetSeries {T : ℝ} (hT : 0 < T) (k : Space)
    {a : ScalarField} (ha : Periodic T a) (hda : Differentiable ℝ a) (F : VectorField)
    (hF : ∀ i, ContDiff ℝ 2 (F i)) (hc : ∀ i, HasCompactSupport (F i)) :
    curl (fun i => a * curl (fun j => floquetSeries T k (F j)) i) =
      fun i => floquetSeries T k (curl (fun j => a * curl F j) i) := by
  have hD (i j : Axis) : Differentiable ℝ (partialD j (F i)) :=
    (contDiff_partialD j (hF i)).differentiable (by norm_num)
  have hC (i j : Axis) : HasCompactSupport (partialD j (F i)) := (hc i).fderiv_apply (𝕜 := ℝ) _
  have hcurld (i : Axis) : Differentiable ℝ (curl F i) := by
    fin_cases i <;> exact (hD _ _).sub (hD _ _)
  have hcurlc (i : Axis) : HasCompactSupport (curl F i) := by
    fin_cases i <;> exact (hC _ _).sub (hC _ _)
  rw [curl_floquetSeries hT k F (fun i => (hF i).differentiable (by norm_num)) hc]
  have hfac (i : Axis) : a * floquetSeries T k (curl F i) = floquetSeries T k (a * curl F i) :=
    (floquetSeries_periodic_mul T k ha _).symm
  simp_rw [hfac]
  exact curl_floquetSeries hT k (fun i => a * curl F i)
    (fun i => hda.mul (hcurld i)) (fun i => (hcurlc i).mul_left)


section Plancherel
open MeasureTheory
open scoped ENNReal BoundedContinuousFunction
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Pointwise Floquet series at a reciprocal-torus parameter. -/
def floquetAt (T : ℝ) (q : BrillouinTorus) (f : ScalarField) (x : Space) : ℂ :=
  ∑' n : Lattice, samples T f x n * UnitAddTorus.mFourier n q

theorem floquetAt_reduced (T : ℝ) (k : Space) (f : ScalarField) :
    floquetAt T (reducedMomentum T k) f = floquetSeries T k f := by
  funext x
  apply tsum_congr
  intro n
  rw [lattice_character, mul_comm]
  rfl

/-- For every x the L² lattice transform of a compactly supported field
agrees almost everywhere in reciprocal space with its explicit finite series. -/
theorem floquetL2_eq_floquetAt {T : ℝ} (hT : 0 < T) {f : ScalarField}
    (hc : HasCompactSupport f) (x : Space) :
    floquetL2 T f x =ᵐ[volume] (fun q : BrillouinTorus => floquetAt T q f x) := by
  classical
  obtain ⟨S, hS⟩ := finite_nearby_cells hT x hc
  have hz {n : Lattice} (hn : n ∉ S) : samples T f x n = 0 := by
    change f (x - latticeVector T n) = 0
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hn (hS x (Metric.mem_ball_self zero_lt_one) n h)
  have hm : Memℓp (samples T f x) 2 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
    apply summable_of_ne_finset_zero (s := S)
    intro n hn
    simp [hz hn]
  let P : C(BrillouinTorus, ℂ) := ∑ n ∈ S, samples T f x n • UnitAddTorus.mFourier n
  have he : floquetL2 T f x = ContinuousMap.toLp (E := ℂ) 2 volume ℂ P := by
    rw [floquetL2, dif_pos hm]
    change latticeFourier ⟨samples T f x, hm⟩ = _
    rw [← (latticeFourier_series ⟨samples T f x, hm⟩).tsum_eq]
    rw [tsum_eq_sum (s := S) (fun n hn => by
      change samples T f x n • UnitAddTorus.mFourierLp 2 n = 0
      rw [hz hn, zero_smul])]
    simp [P, UnitAddTorus.mFourierLp]
  rw [he]
  apply (ContinuousMap.coeFn_toLp volume P).trans
  filter_upwards with q
  change P q = _
  simp only [P, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  exact (tsum_eq_sum (s := S) (fun n hn => by
    change samples T f x n * UnitAddTorus.mFourier n q = 0
    rw [hz hn, zero_mul])).symm

/-- Whole-space energy of a compactly supported smooth test equals its integrated
cell energy computed from the same pointwise Floquet transform that commutes with curl. -/
theorem wholeSpace_parseval_tests {T : ℝ} (hT : 0 < T) {f : ScalarField}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    (∫⁻ x : Space, ENNReal.ofReal (‖f x‖ ^ 2)) =
      ∫⁻ x in cellAt T 0, ENNReal.ofReal (∫ q : BrillouinTorus, ‖floquetAt T q f x‖ ^ 2) := by
  rw [wholeSpace_parseval hT hf.measurable (hf.memLp_of_hasCompactSupport hc)]
  apply lintegral_congr
  intro x
  congr 1
  apply integral_congr_ae
  filter_upwards [floquetL2_eq_floquetAt hT hc x] with q hq
  rw [hq]

end Plancherel

end Maxwell.Bloch
