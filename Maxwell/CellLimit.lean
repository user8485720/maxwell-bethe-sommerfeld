import Maxwell.CellModes
import Maxwell.LongitudinalStability

/-! # Compactness of approximate cell modes under changes of material and momentum -/

noncomputable section
namespace Maxwell.Fiber
open Set Filter
open scoped Topology InnerProductSpace

theorem bound_of_residual {X : Type*} [NormedAddCommGroup X] (c v : ℕ → X)
    {M : ℝ} (h : ∀ n, ‖v n‖ ≤ M) (hr : Tendsto (fun n => c n - v n) atTop (𝓝 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖c n‖ ≤ B := by
  obtain ⟨b, hb, hb'⟩ := (Metric.isBounded_range_of_tendsto _ hr).exists_pos_norm_le
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0)
  refine ⟨b + M, by positivity, fun n => ?_⟩
  calc
    ‖c n‖ = ‖(c n - v n) + v n‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hb' _ ⟨n, rfl⟩) (h n))

theorem uniform_projection_ball {a : ℝ} (ha : 0 < a) (k : Wave)
    (u c : ℕ → CellL2) (hu : ∀ n, CellCurl a k (u n) (c n))
    (hu' : ∀ n, ‖u n‖ ≤ 1) {B : ℝ} (hB : 0 ≤ B) (hc : ∀ n, ‖c n‖ ≤ B) :
    ∃ S : Set CellL2, IsCompact S ∧ ∀ n, (curlKernel a k)ᗮ.starProjection (u n) ∈ S := by
  let R := 1 + B
  refine ⟨_, compact_closure_transverse_formBall ha k (R := R) (by dsimp [R]; positivity), fun n => ?_⟩
  refine subset_closure ⟨c n, (hu n).transverse_project, ?_⟩
  have h := ((curlKernel a k)ᗮ.norm_starProjection_apply_le (u n)).trans (hu' n)
  dsimp [R]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, pow_le_pow_left₀ (norm_nonneg _) (hc n) 2, hB]

theorem curlFree_tendsto {a : ℝ} {k : Wave} (H E d : ℕ → CellL2)
    {z : ℂ} (hz : z ≠ 0) (hE : ∀ n, CellCurl a k (E n) (d n))
    (hr : Tendsto (fun n => d n - z • H n) atTop (𝓝 0)) :
    Tendsto (fun n => (curlKernel a k).starProjection (H n)) atTop (𝓝 0) := by
  let K := curlKernel a k
  have hProj (n : ℕ) : K.starProjection (d n) = 0 :=
    Submodule.eq_starProjection_of_mem_orthogonal K.zero_mem
      (by simpa only [sub_zero] using (hE n).range_orthogonal)
  have e := ((K.starProjection.continuous.tendsto 0).comp hr).const_smul (-z⁻¹)
  simpa only [Function.comp_apply, map_zero, map_sub, map_smul, hProj, zero_sub,
    smul_neg, neg_smul, neg_neg, smul_smul, neg_mul, inv_mul_cancel₀ hz, one_smul, smul_zero] using e

theorem tendsto_curlShift_of_bounded {k : Wave} (kn : ℕ → Wave) (hk : Tendsto kn atTop (𝓝 k))
    (u : ℕ → CellL2) (hu : ∀ n, ‖u n‖ ≤ 1) :
    Tendsto (fun n => curlShift (k - kn n) (u n)) atTop (𝓝 0) := by
  have he : Continuous (fun q : Wave => Real.sqrt (energy (k-q))) := by unfold energy; fun_prop
  have hlim : Tendsto (fun n => Real.sqrt (energy (k-kn n))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, energy, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, Real.sqrt_zero] using (he.tendsto k).comp hk
  apply tendsto_zero_iff_norm_tendsto_zero.2
  apply squeeze_zero (fun n => norm_nonneg _) _ hlim
  intro n
  calc
    _ ≤ ‖curlShift (k-kn n)‖ * ‖u n‖ := (curlShift _).le_opNorm _
    _ ≤ Real.sqrt (energy (k-kn n)) * 1 := mul_le_mul (norm_curlShift_le _) (hu n) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := mul_one _


private theorem apply_tendsto_of_uniform_bound (Aₙ : ℕ → CellL2 →L[ℂ] CellL2)
    (A : CellL2 →L[ℂ] CellL2) {M : ℝ} (hM : ∀ n, ‖Aₙ n‖ ≤ M)
    (hA : ∀ u, Tendsto (fun n => Aₙ n u) atTop (𝓝 (A u)))
    {E : ℕ → CellL2} {v : CellL2} (hE : Tendsto E atTop (𝓝 v)) :
    Tendsto (fun n => Aₙ n (E n)) atTop (𝓝 (A v)) := by
  have he : Tendsto (fun n => E n - v) atTop (𝓝 0) := by
    simpa using hE.sub (tendsto_const_nhds (x := v))
  have he' : Tendsto (fun n => Aₙ n (E n - v)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ((Aₙ n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _)))
    simpa only [norm_zero, mul_zero] using he.norm.const_mul M
  simpa only [map_sub, sub_add_cancel, zero_add] using he'.add (hA v)

/-- A normalized approximate pair at a fixed momentum has a normalized exact
limit pair when the uniformly coercive materials converge strongly on fixed
vectors. Both longitudinal and transverse electric oscillations are accounted for. -/
theorem exact_pair_of_approximate {a : ℝ} (ha : 0 < a) (k : Wave) {z : ℂ} (hz : z ≠ 0)
    (Aₙ : ℕ → CellL2 →L[ℂ] CellL2) (A : CellL2 →L[ℂ] CellL2)
    {m M : ℝ} (hm : 0 < m) (hM : ∀ n, ‖Aₙ n‖ ≤ M)
    (hcₙ : ∀ n v, m * ‖v‖^2 ≤ (inner ℂ v (Aₙ n v)).re)
    (hc : ∀ v, m * ‖v‖^2 ≤ (inner ℂ v (A v)).re)
    (hA : ∀ v, Tendsto (fun n => Aₙ n v) atTop (𝓝 (A v)))
    (H c E d : ℕ → CellL2) (hH : ∀ n, CellCurl a k (H n) (c n))
    (hE : ∀ n, CellCurl a k (E n) (d n)) (hn : ∀ n, ‖H n‖ + ‖E n‖ = 1)
    (hr : Tendsto (fun n => c n - Aₙ n (E n)) atTop (𝓝 0))
    (hs : Tendsto (fun n => d n - z • H n) atTop (𝓝 0)) :
    ∃ u v : CellL2, ‖u‖ + ‖v‖ = 1 ∧ CellCurl a k u (A v) ∧ CellCurl a k v (z • u) := by
  let K := curlKernel a k
  have h₁ (n : ℕ) : ‖H n‖ ≤ 1 := by linarith [hn n, norm_nonneg (E n)]
  have h₂ (n : ℕ) : ‖E n‖ ≤ 1 := by linarith [hn n, norm_nonneg (H n)]
  have hM' : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨B, hB, hb⟩ := bound_of_residual c (fun n => Aₙ n (E n)) (M := M)
    (fun n => ((Aₙ n).le_opNorm _).trans (by
      simpa only [mul_one] using (mul_le_mul (hM n) (h₂ n) (norm_nonneg _) hM'))) hr
  obtain ⟨D, hD, hd⟩ := bound_of_residual d (fun n => z • H n) (M := ‖z‖)
    (fun n => by rw [norm_smul]; simpa only [mul_one] using mul_le_mul_of_nonneg_left (h₁ n) (norm_nonneg z)) hs
  obtain ⟨S, hS, hmS⟩ := uniform_projection_ball ha k H c hH h₁ hB hb
  obtain ⟨Q, hQ, hmQ⟩ := uniform_projection_ball ha k E d hE h₂ hD hd
  let vseq (n : ℕ) := (Kᗮ.starProjection (H n), Kᗮ.starProjection (E n))
  have hmseq (n : ℕ) : vseq n ∈ S ×ˢ Q := ⟨hmS n, hmQ n⟩
  obtain ⟨p, _, φ, hφ, hlim⟩ := (hS.prod hQ).tendsto_subseq hmseq
  have hφ' := hφ.tendsto_atTop
  have hu : Tendsto (H ∘ φ) atTop (𝓝 p.1) := by
    have h := ((continuous_fst.tendsto p).comp hlim).add ((curlFree_tendsto H E d hz hE hs).comp hφ')
    simpa only [Function.comp_apply, vseq, Submodule.starProjection_orthogonal_val, K, sub_add_cancel, add_zero] using h
  have ht : Tendsto (fun l => E (φ l) - K.starProjection (E (φ l))) atTop (𝓝 p.2) := by
    simpa only [Function.comp_apply, vseq, Submodule.starProjection_orthogonal_val] using
      (continuous_snd.tendsto p).comp hlim
  have hd₀ (n : ℕ) : K.starProjection (c n) = 0 :=
    Submodule.eq_starProjection_of_mem_orthogonal K.zero_mem (by simpa only [sub_zero] using (hH n).range_orthogonal)
  have hdef : Tendsto (fun n => K.starProjection (Aₙ (φ n) (E (φ n)))) atTop (𝓝 0) := by
    have h := (((K.starProjection.continuous.tendsto 0).comp hr).comp hφ').neg
    simpa only [Function.comp_apply, map_zero, map_sub, hd₀, zero_sub, neg_neg, neg_zero] using h
  obtain ⟨v, hv, _⟩ := Maxwell.tendsto_of_starProjection_defect K (Aₙ ∘ φ) A hm
    (fun n => hM (φ n)) (fun n => hcₙ (φ n)) hc (fun w => (hA w).comp hφ')
    (E := E ∘ φ) ht hdef
  have hCv : Tendsto (c ∘ φ) atTop (𝓝 (A v)) := by
    have hv' := apply_tendsto_of_uniform_bound (Aₙ ∘ φ) A (fun n => hM (φ n)) (fun w => (hA w).comp hφ') hv
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using (hr.comp hφ').add hv'
  have hDu : Tendsto (d ∘ φ) atTop (𝓝 (z • p.1)) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using (hs.comp hφ').add (hu.const_smul z)
  refine ⟨p.1, v, ?_, CellCurl.of_tendsto (fun n => hH (φ n)) hu hCv,
    CellCurl.of_tendsto (fun n => hE (φ n)) hv hDu⟩
  have hnorm := hu.norm.add hv.norm
  exact (tendsto_nhds_unique hnorm
    (show Tendsto (fun n => ‖(H ∘ φ) n‖ + ‖(E ∘ φ) n‖) atTop (𝓝 1) by
      simp only [Function.comp_apply, hn]; exact tendsto_const_nhds))

end Maxwell.Fiber
