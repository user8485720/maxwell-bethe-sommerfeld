import Maxwell.FiberStability
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # The full cell curl graph and magnetic compactness at positive energy -/

noncomputable section
namespace Maxwell.Fiber

open Filter Set
open scoped Topology InnerProductSpace

set_option maxHeartbeats 900000

/-- Fourier graph of the full cell curl, including longitudinal polarizations. -/
def CellCurl (a : ℝ) (k : Wave) (u c : CellL2) : Prop :=
  ∀ n, curl (wave a k n) (u n) = c n

protected theorem CellCurl.sub {a : ℝ} {k : Wave} {u c v d : CellL2}
    (hu : CellCurl a k u c) (hv : CellCurl a k v d) : CellCurl a k (u-v) (c-d) := by
  intro n
  change curlL _ (u n - v n) = c n - d n
  exact (map_sub _ _ _).trans (congrArg₂ (· - ·) (hu n) (hv n))

protected theorem CellCurl.smul {a : ℝ} {k : Wave} {u c : CellL2}
    (hu : CellCurl a k u c) (s : ℂ) : CellCurl a k (s • u) (s • c) := by
  intro n
  change curlL _ (s • u n) = s • c n
  exact (map_smul _ _ _).trans (congrArg (s • ·) (hu n))

protected theorem CellCurl.of_tendsto {a : ℝ} {k : Wave} {u c : ℕ → CellL2}
    {v d : CellL2} (h : ∀ i, CellCurl a k (u i) (c i))
    (hu : Tendsto u atTop (𝓝 v)) (hc : Tendsto c atTop (𝓝 d)) : CellCurl a k v d := by
  intro n
  exact tendsto_nhds_unique_of_eventuallyEq
    (((curlL (wave a k n)).comp (modeL n)).continuous.continuousAt.tendsto.comp hu)
    ((modeL n).continuous.continuousAt.tendsto.comp hc) (Eventually.of_forall fun i => h i n)

theorem curl_symmetric (q : Wave) (u v : Polarization) :
    inner ℂ (curl q u) v = inner ℂ u (curl q v) := by
  simp [PiLp.inner_apply, curl, Fin.sum_univ_three]
  ring

protected theorem CellCurl.green {a : ℝ} {k : Wave} {u c v d : CellL2}
    (hu : CellCurl a k u c) (hv : CellCurl a k v d) : inner ℂ c v = inner ℂ u d := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun n => by rw [← hu n, ← hv n, curl_symmetric]

/-- Fields whose full cell curl vanishes. -/
def curlKernel (a : ℝ) (k : Wave) : Submodule ℂ CellL2 :=
  ⨅ n, ((curlL (wave a k n)).comp (modeL n)).ker

theorem mem_curlKernel {a : ℝ} {k : Wave} {u : CellL2} :
    u ∈ curlKernel a k ↔ CellCurl a k u 0 := Submodule.mem_iInf _

theorem isClosed_curlKernel (a : ℝ) (k : Wave) :
    IsClosed (curlKernel a k : Set CellL2) := by
  simp only [curlKernel, Submodule.coe_iInf]
  exact isClosed_iInter fun n => ((curlL (wave a k n)).comp (modeL n)).isClosed_ker

instance (a : ℝ) (k : Wave) : CompleteSpace (curlKernel a k) :=
  (isClosed_curlKernel a k).completeSpace_coe

private def axial (q : Wave) : Polarization := WithLp.toLp 2 (fun j => (q j : ℂ))

private theorem curl_axial (q : Wave) : curl q (axial q) = 0 := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [curl, axial] <;> ring

theorem dot_eq_zero_of_mem_curlKernel_orthogonal {a : ℝ} {k : Wave} {u : CellL2}
    (hu : u ∈ (curlKernel a k)ᗮ) (n : Lattice) : dot (wave a k n) (u n) = 0 := by
  classical
  let q := wave a k n
  let e : CellL2 := lp.single 2 n (axial q)
  have he : e ∈ curlKernel a k := by
    apply mem_curlKernel.mpr
    intro m
    by_cases h : m = n
    · subst m
      simpa [e] using curl_axial q
    · change curlL (wave a k m) ((lp.single 2 n (axial q) : CellL2) m) = 0
      have hs : (lp.single 2 n (axial q) : CellL2) m = 0 := Pi.single_eq_of_ne h _
      rw [hs, map_zero]
  have Hz := Submodule.inner_right_of_mem_orthogonal he hu
  rw [show inner ℂ e u = inner ℂ (axial q) (u n) from lp.inner_single_left _ _ _] at Hz
  simpa [dot, axial, PiLp.inner_apply, RCLike.inner_apply', mul_comm, q] using Hz

theorem CellCurl.range_orthogonal {a : ℝ} {k : Wave} {u c : CellL2}
    (h : CellCurl a k u c) : c ∈ (curlKernel a k)ᗮ := by
  intro v hv
  have e := (mem_curlKernel.mp hv).green h
  simpa using e.symm

/-- Removing the curl-free component gives a transverse field with the same curl. -/
theorem CellCurl.transverse_project {a : ℝ} {k : Wave} {u c : CellL2}
    (h : CellCurl a k u c) :
    TransverseCurl a k ((curlKernel a k)ᗮ.starProjection u) c := by
  let K := curlKernel a k
  have hz := mem_curlKernel.mp (K.starProjection_apply_mem u)
  intro n
  refine ⟨dot_eq_zero_of_mem_curlKernel_orthogonal (Kᗮ.starProjection_apply_mem u) n, ?_⟩
  rw [Submodule.starProjection_orthogonal_val]
  simpa only [sub_zero] using h.sub hz n

theorem isClosed_cellCurl (a : ℝ) (k : Wave) :
    IsClosed {p : CellL2 × CellL2 | CellCurl a k p.1 p.2} := by
  change IsClosed {p : CellL2 × CellL2 | ∀ n,
    curlL (wave a k n) (modeL n p.1) = modeL n p.2}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun n => isClosed_eq
    (((curlL (wave a k n)).comp (modeL n)).continuous.comp continuous_fst)
    ((modeL n).continuous.comp continuous_snd)

/-- At nonzero energy the second Maxwell residual controls the entire curl-free
part of the magnetic field. The transverse part has compact graph balls. -/
theorem magnetic_compactness {a : ℝ} (ha : 0 < a) (k : Wave)
    (T : CellL2 →L[ℂ] CellL2) {z : ℂ} (hz : z ≠ 0)
    (H c E d : ℕ → CellL2) (hH : ∀ n, CellCurl a k (H n) (c n))
    (hE : ∀ n, CellCurl a k (E n) (d n)) (hnorm : ∀ n, ‖H n‖ + ‖E n‖ = 1)
    (hr : Tendsto (fun n => c n - T (E n)) atTop (𝓝 0))
    (hs : Tendsto (fun n => d n - z • H n) atTop (𝓝 0)) :
    ∃ (u : CellL2) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (H ∘ φ) atTop (𝓝 u) := by
  let K := curlKernel a k
  have hProj (n : ℕ) : K.starProjection (d n) = 0 :=
    Submodule.eq_starProjection_of_mem_orthogonal K.zero_mem (by simpa only [sub_zero] using (hE n).range_orthogonal)
  have hk : Tendsto (fun n => K.starProjection (H n)) atTop (𝓝 0) := by
    have e0 := (K.starProjection.continuous.tendsto 0).comp hs
    have e := e0.const_smul (-z⁻¹)
    simpa only [Function.comp_apply, map_zero, map_sub, map_smul, hProj, zero_sub,
      smul_neg, neg_smul, neg_neg, smul_smul, neg_mul, inv_mul_cancel₀ hz, one_smul, smul_zero] using e
  obtain ⟨B, hB, hb⟩ := (Metric.isBounded_range_of_tendsto _ hr).exists_pos_norm_le
  have hcurl (n : ℕ) : ‖c n‖ ≤ B + ‖T‖ := by
    calc
      ‖c n‖ = ‖(c n - T (E n)) + T (E n)‖ := by rw [sub_add_cancel]
      _ ≤ ‖c n - T (E n)‖ + ‖T (E n)‖ := norm_add_le _ _
      _ ≤ B + ‖T‖ := add_le_add (hb _ ⟨n, rfl⟩) ((T.le_opNorm _).trans (by
        calc
          _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (by linarith [hnorm n, norm_nonneg (H n)]) (norm_nonneg _)
          _ = _ := mul_one _))
  let R := 1 + (B + ‖T‖)
  let S := closure {u : CellL2 | ∃ v : CellL2, TransverseCurl a k u v ∧ ‖u‖^2 + ‖v‖^2 ≤ R^2}
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hmem (n : ℕ) : Kᗮ.starProjection (H n) ∈ S := by
    refine subset_closure ⟨c n, (hH n).transverse_project, ?_⟩
    have hp : ‖Kᗮ.starProjection (H n)‖ ≤ 1 :=
      (Kᗮ.norm_starProjection_apply_le _).trans (by linarith [hnorm n, norm_nonneg (E n)])
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) hp 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) (hcurl n) 2
    dsimp [R]
    nlinarith [norm_nonneg T]
  obtain ⟨u, _, φ, hφ, hu⟩ := (compact_closure_transverse_formBall ha k hR).tendsto_subseq hmem
  refine ⟨u, φ, hφ, ?_⟩
  have sum := hu.add (hk.comp hφ.tendsto_atTop)
  simpa only [Function.comp_apply, Submodule.starProjection_orthogonal_val, sub_add_cancel, add_zero] using sum

end Maxwell.Fiber
