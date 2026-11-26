import MaxwellND.CellCompact
import MaxwellND.Constitutive
import Maxwell.CellWeak

/-! Uniform positive-energy gap transfer under convergent cell correctors. -/

noncomputable section

namespace MaxwellND.Cell

open Filter Set Topology TopologicalSpace
open scoped InnerProductSpace BigOperators

variable {dimen : ℕ}

private theorem electric_separable : SeparableSpace (Electric dimen) := by
  classical
  let d (x : Σ s : Finset (Lattice dimen), s → ℕ) : Electric dimen :=
    ∑ i : x.1, lp.single (E := fun _ : Lattice dimen => ElectricMode dimen) 2 i.val
      (denseSeq (ElectricMode dimen) (x.2 i))
  apply SeparableSpace.of_denseRange d
  intro u
  apply isClosed_closure.mem_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) u)
  refine Eventually.of_forall fun s => ?_
  let F (v : s → ElectricMode dimen) : Electric dimen :=
    ∑ i : s, lp.single (E := fun _ : Lattice dimen => ElectricMode dimen) 2 i.val (v i)
  let D : (s → ℕ) → (s → ElectricMode dimen) :=
    fun x i => denseSeq (ElectricMode dimen) (x i)
  have hD : DenseRange D := DenseRange.piMap (fun _ => denseRange_denseSeq _)
  have hF : Continuous F := continuous_finset_sum _ fun i _ =>
    (lp.singleContinuousLinearMap ℂ (fun _ : Lattice dimen => ElectricMode dimen) 2
      i.val).continuous.comp (continuous_apply i)
  have himage : F '' range D ⊆ range d := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨⟨s, x⟩, rfl⟩
  have hmem : F (fun i => u i.val) ∈ closure (range d) :=
    closure_mono himage (image_closure_subset_closure_image hF
      (mem_image_of_mem F (hD fun i => u i.val)))
  have he : F (fun i => u i.val) = ∑ i ∈ s,
      lp.single (E := fun _ : Lattice dimen => ElectricMode dimen) 2 i (u i) := by
    change (∑ i : s, lp.single (E := fun _ : Lattice dimen => ElectricMode dimen) 2 i.val (u i.val)) = _
    rw [← Finset.attach_eq_univ]
    exact Finset.sum_attach s
      (fun i => lp.single (E := fun _ : Lattice dimen => ElectricMode dimen) 2 i (u i))
  exact he ▸ hmem

theorem exists_weak_electric_subsequence (u : ℕ → Electric dimen) (B : ℝ)
    (h : ∀ n, ‖u n‖ ≤ B) :
    ∃ (v : Electric dimen) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ w : Electric dimen, Tendsto (fun n => inner ℂ w (u (φ n))) atTop (𝓝 (inner ℂ w v)) := by
  letI := electric_separable (dimen := dimen)
  let f (n : ℕ) : WeakDual ℂ (Electric dimen) :=
    StrongDual.toWeakDual (InnerProductSpace.toDual ℂ (Electric dimen) (u n))
  have hf (n : ℕ) : f n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℂ (Electric dimen)) B := by
    change WeakDual.toStrongDual (f n) ∈ Metric.closedBall _ _
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖InnerProductSpace.toDual ℂ (Electric dimen) (u n)‖ ≤ B
    simpa only [LinearIsometryEquiv.norm_map] using h n
  obtain ⟨g, _, φ, hφ, hg⟩ := (WeakDual.isSeqCompact_closedBall ℂ (Electric dimen) 0 B) hf
  let v := (InnerProductSpace.toDual ℂ (Electric dimen)).symm (WeakDual.toStrongDual g)
  refine ⟨v, φ, hφ, fun w => ?_⟩
  have hg' := (WeakDual.eval_continuous (𝕜 := ℂ) w).continuousAt.tendsto.comp hg
  change Tendsto (fun n => inner ℂ (u (φ n)) w) atTop (𝓝 (WeakDual.toStrongDual g w)) at hg'
  rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (E := Electric dimen)] at hg'
  change Tendsto (fun n => inner ℂ (u (φ n)) w) atTop (𝓝 (inner ℂ v w)) at hg'
  simpa only [← starRingEnd_apply, inner_conj_symm] using hg'.star

private def evalLpMode {ι H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (i : ι) :
    lp (fun _ : ι => H) 2 →L[ℂ] H :=
  LinearMap.mkContinuous (⟨⟨fun u => u i, fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
    lp (fun _ : ι => H) 2 →ₗ[ℂ] H) 1
    (fun u => by simpa using lp.norm_apply_le_norm (by norm_num) u i)

theorem electric_coordinates_of_weak {u : ℕ → Electric dimen} {v : Electric dimen}
    (hu : ∀ w : Electric dimen, Tendsto (fun n => inner ℂ w (u n)) atTop (𝓝 (inner ℂ w v)))
    (m : Lattice dimen) (i : Fin dimen) :
    Tendsto (fun n => u n m i) atTop (𝓝 (v m i)) := by
  let L := (PiLp.proj 2 (fun _ : Fin dimen => ℂ) i).comp
    (evalLpMode (H := ElectricMode dimen) m)
  change Tendsto (fun n => L (u n)) atTop (𝓝 (L v))
  simpa only [InnerProductSpace.toDual_symm_apply] using
    hu ((InnerProductSpace.toDual ℂ (Electric dimen)).symm L)

theorem magnetic_coordinates_of_strong {B : ℕ → Magnetic dimen} {b : Magnetic dimen}
    (hB : Tendsto B atTop (𝓝 b)) (m : Lattice dimen) (ij : Fin dimen × Fin dimen) :
    Tendsto (fun n => B n m ij) atTop (𝓝 (b m ij)) :=
  ((PiLp.continuous_apply 2 _ ij).tendsto _).comp
    (((evalLpMode (H := MagneticMode dimen) m).continuous.tendsto b).comp hB)

theorem wave_component_tendsto {k : ℕ → Symbol.Wavevector dimen}
    {k₀ : Symbol.Wavevector dimen} (hk : Tendsto k atTop (𝓝 k₀))
    (m : Lattice dimen) (i : Fin dimen) :
    Tendsto (fun n => Symbol.component (wave (k n) m) i) atTop
      (𝓝 (Symbol.component (wave k₀ m) i)) := by
  exact (Complex.continuous_ofReal.tendsto _).comp
    ((((continuous_apply i).tendsto k₀).comp hk).const_add (2 * Real.pi * (m i : ℝ)))

/-- Moving wavevectors preserve the weak electric and strong magnetic graph equations. -/
theorem exterior_limit_moving {k : ℕ → Symbol.Wavevector dimen}
    {k₀ : Symbol.Wavevector dimen} {z : ℕ → ℝ} {z₀ : ℝ}
    {E : ℕ → Electric dimen} {e : Electric dimen} {B : ℕ → Magnetic dimen} {b : Magnetic dimen}
    (hk : Tendsto k atTop (𝓝 k₀)) (hz : Tendsto z atTop (𝓝 z₀))
    (hE : ∀ w : Electric dimen, Tendsto (fun n => inner ℂ w (E n)) atTop (𝓝 (inner ℂ w e)))
    (hB : Tendsto B atTop (𝓝 b))
    (h : ∀ n, Exterior (k n) (E n) ((z n : ℂ) • B n)) :
    Exterior k₀ e ((z₀ : ℂ) • b) := by
  intro m
  apply PiLp.ext
  rintro ⟨i,j⟩
  have hleft := (((wave_component_tendsto hk m i).mul (electric_coordinates_of_weak hE m j)).sub
    ((wave_component_tendsto hk m j).mul (electric_coordinates_of_weak hE m i))).const_mul Complex.I
  have hright := ((Complex.continuous_ofReal.tendsto z₀).comp hz).mul
    (magnetic_coordinates_of_strong hB m (i,j))
  have heq (n : ℕ) :
      Complex.I * (Symbol.component (wave (k n) m) i * E n m j -
        Symbol.component (wave (k n) m) j * E n m i) =
        (z n : ℂ) * B n m (i,j) := by
    have hh := congrArg (fun t : MagneticMode dimen => t (i,j)) (h n m)
    exact hh
  exact tendsto_nhds_unique_of_eventuallyEq hleft hright (Eventually.of_forall heq)

theorem codifferential_limit_moving {k : ℕ → Symbol.Wavevector dimen}
    {k₀ : Symbol.Wavevector dimen} {D : ℕ → Electric dimen} {d : Electric dimen}
    {B : ℕ → Magnetic dimen} {b : Magnetic dimen}
    (hk : Tendsto k atTop (𝓝 k₀))
    (hD : ∀ w : Electric dimen, Tendsto (fun n => inner ℂ w (D n)) atTop (𝓝 (inner ℂ w d)))
    (hB : Tendsto B atTop (𝓝 b))
    (h : ∀ n, Codifferential (k n) (B n) (D n)) :
    Codifferential k₀ b d := by
  intro m
  apply PiLp.ext
  intro j
  have hleft := (tendsto_finset_sum Finset.univ fun i _ =>
    (wave_component_tendsto hk m i).mul
      (magnetic_coordinates_of_strong hB m (i,j))).const_mul (-Complex.I)
  have hright := electric_coordinates_of_weak hD m j
  have heq (n : ℕ) :
      -Complex.I * ∑ i, Symbol.component (wave (k n) m) i * B n m (i,j) = D n m j := by
    exact congrArg (fun t : ElectricMode dimen => t j) (h n m)
  exact tendsto_nhds_unique_of_eventuallyEq hleft hright (Eventually.of_forall heq)

private theorem scale_pair {k : Symbol.Wavevector dimen} {A : Electric dimen →L[ℂ] Electric dimen}
    {z : ℝ} {B : Magnetic dimen} {E : Electric dimen} (h : Pair k A z B E) (a : ℂ) :
    Pair k A z (a • B) (a • E) := by
  constructor
  · intro m
    change codifferentialMode (wave k m) (a • B m) = (A (a • E)) m
    rw [map_smul, map_smul, h.1 m]
    rfl
  · intro m
    change exteriorMode (wave k m) (a • E m) = (z : ℂ) • a • B m
    rw [map_smul, h.2 m, smul_comm]
    rfl

private theorem normalized_pair {k : Symbol.Wavevector dimen}
    {A : Electric dimen →L[ℂ] Electric dimen} {z : ℝ} (hz : z ≠ 0)
    {B : Magnetic dimen} {E : Electric dimen} (h : Pair k A z B E) (hne : B ≠ 0 ∨ E ≠ 0) :
    ∃ B' : Magnetic dimen, ∃ E' : Electric dimen, Pair k A z B' E' ∧ ‖E'‖ = 1 := by
  have hE : E ≠ 0 := by
    intro he
    rcases hne with hb | hne
    · apply hb
      apply lp.ext
      funext m
      have hh := h.2 m
      rw [he] at hh
      change exteriorMode (wave k m) 0 = (z : ℂ) • B m at hh
      have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz
      exact (smul_eq_zero.mp ((map_zero _).symm.trans hh).symm).resolve_left hz'
    · exact hne he
  let a : ℂ := (‖E‖⁻¹ : ℝ)
  refine ⟨a • B, a • E, scale_pair h a, ?_⟩
  rw [norm_smul]
  change ‖((‖E‖⁻¹ : ℝ) : ℂ)‖ * ‖E‖ = 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hE)]

private theorem pair_energy {k : Symbol.Wavevector dimen}
    {A : Electric dimen →L[ℂ] Electric dimen} {z : ℝ} (hz : z ≠ 0)
    {B : Magnetic dimen} {E : Electric dimen} (h : Pair k A z B E) :
    z * ‖B‖ ^ 2 = 2 * (inner ℂ (A E) E).re := by
  have hg := green (fun m => (pair_closed hz h m).choose) h.2 h.1
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K] at hg
  have hr := congrArg Complex.re hg
  simpa [← Complex.ofReal_pow, Complex.mul_re] using hr

/-- Corrected constitutive convergence preserves exclusion on every compact
wavevector set and compact positive energy interval. Correctors may be
constructed along the selected sequence of material indices and wavevectors. -/
theorem eventually_noPair_of_moving_cellCorrectors
    (Aₙ : ℕ → Electric dimen →L[ℂ] Electric dimen)
    (A : Electric dimen →L[ℂ] Electric dimen)
    {m M : ℝ} (hm : 0 < m) (hM : ∀ n, ‖Aₙ n‖ ≤ M)
    (hco : ∀ n w, m * ‖w‖ ^ 2 ≤ (inner ℂ (Aₙ n w) w).re)
    (hsa : ∀ n, IsSelfAdjoint (Aₙ n)) (hsA : IsSelfAdjoint A)
    {K : Set (Symbol.Wavevector dimen)} (hK : IsCompact K)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hcorr : ∀ (ι : ℕ → ℕ), Tendsto ι atTop atTop →
      ∀ k : ℕ → Symbol.Wavevector dimen, (∀ j, k j ∈ K) →
        HasMovingCellCorrectors k (Aₙ ∘ ι) A)
    (hex : ∀ k ∈ K, ∀ z ∈ Icc a b, ∀ B E, Pair k A z B E → B = 0 ∧ E = 0) :
    ∀ᶠ n : ℕ in atTop,
      ∀ k ∈ K, ∀ z ∈ Icc a b, ∀ B E, Pair k (Aₙ n) z B E → B = 0 ∧ E = 0 := by
  classical
  by_contra hfail
  have hfreq : ∃ᶠ n : ℕ in atTop, ∃ k ∈ K, ∃ z ∈ Icc a b,
      ∃ B E, Pair k (Aₙ n) z B E ∧ (B ≠ 0 ∨ E ≠ 0) := by
    push_neg at hfail
    refine hfail.mono ?_
    rintro n ⟨k,hk,z,hz,B,E,hp,hn⟩
    refine ⟨k,hk,z,hz,B,E,hp,?_⟩
    by_cases hB : B = 0
    · exact Or.inr (hn hB)
    · exact Or.inl hB
  obtain ⟨ι,hι,hbad⟩ := extraction_of_frequently_atTop hfreq
  choose k hk z hz H E hpair hne using hbad
  obtain ⟨p, hp, μ, hμ, hlimit⟩ :=
    (hK.prod isCompact_Icc).tendsto_subseq (fun n => show (k n, z n) ∈ K ×ˢ Icc a b from ⟨hk n,hz n⟩)
  have hk₀ : Tendsto (k ∘ μ) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hlimit
  have hz₀ : Tendsto (z ∘ μ) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hlimit
  have hza (j : ℕ) : 0 < z j := ha.trans_le (hz j).1
  choose H' E' hpair' hn using fun j => normalized_pair (hza j).ne' (hpair j) (hne j)
  let D (j : ℕ) := Aₙ (ι j) (E' j)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hD (j : ℕ) : ‖D j‖ ≤ M := by
    exact ((Aₙ (ι j)).le_opNorm (E' j)).trans (by rw [hn, mul_one]; exact hM _)
  have henergy (j : ℕ) : z j * ‖H' j‖ ^ 2 = 2 * (inner ℂ (D j) (E' j)).re :=
    pair_energy (hza j).ne' (hpair' j)
  have hlow (j : ℕ) : 2 * m ≤ z j * ‖H' j‖ ^ 2 := by
    have hh := hco (ι j) (E' j)
    rw [hn, one_pow, mul_one] at hh
    rw [henergy]
    linarith
  have hhigh (j : ℕ) : z j * ‖H' j‖ ^ 2 ≤ 2 * M := by
    have hh := (Complex.re_le_norm (inner ℂ (D j) (E' j))).trans (norm_inner_le_norm _ _)
    rw [hn, mul_one] at hh
    rw [henergy]
    linarith [hD j]
  let R := Real.sqrt (2 * M / a)
  have hH (j : ℕ) : ‖H' j‖ ≤ R := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * M / a)]
    apply (le_div_iff₀ ha).mpr
    have hh := mul_le_mul_of_nonneg_right (hz j).1 (sq_nonneg ‖H' j‖)
    linarith [hhigh j]
  obtain ⟨L,hKL⟩ := hK.isBounded.subset_closedBall (0 : Symbol.Wavevector dimen)
  have hkL (j : ℕ) (i : Fin dimen) : |k j i| ≤ L := by
    have hh := hKL (hk j)
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    have hp : |k j i| ≤ ‖k j‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (k j) i
    exact hp.trans hh
  let C := max R M
  have hC : 0 ≤ C := hM₀.trans (le_max_right _ _)
  obtain ⟨B,φ,hφ,hB⟩ := exists_strong_subsequence_closed L C hC
    (k ∘ μ) (H' ∘ μ) (D ∘ μ) (fun j i => hkL _ _)
    (fun j => pair_closed (hza _).ne' (hpair' _)) (fun j => (hpair' _).1)
    (fun j => (hH _).trans (le_max_left _ _)) (fun j => (hD _).trans (le_max_right _ _))
  obtain ⟨e,ψ,hψ,he⟩ := exists_weak_electric_subsequence (E' ∘ μ ∘ φ) 1
    (fun j => (hn _).le)
  obtain ⟨d,σ,hσ,hd⟩ := exists_weak_electric_subsequence (D ∘ μ ∘ φ ∘ ψ) M
    (fun j => hD _)
  let τ := μ ∘ φ ∘ ψ ∘ σ
  have hτ : Tendsto τ atTop atTop :=
    hμ.tendsto_atTop.comp (hφ.tendsto_atTop.comp (hψ.tendsto_atTop.comp hσ.tendsto_atTop))
  have ht₁ : Tendsto (k ∘ τ) atTop (𝓝 p.1) :=
    hk₀.comp (hφ.tendsto_atTop.comp (hψ.tendsto_atTop.comp hσ.tendsto_atTop))
  have ht₂ : Tendsto (z ∘ τ) atTop (𝓝 p.2) :=
    hz₀.comp (hφ.tendsto_atTop.comp (hψ.tendsto_atTop.comp hσ.tendsto_atTop))
  have htB : Tendsto (H' ∘ τ) atTop (𝓝 B) :=
    hB.comp (hψ.tendsto_atTop.comp hσ.tendsto_atTop)
  have htE (w : Electric dimen) :
      Tendsto (fun n => inner ℂ w (E' (τ n))) atTop (𝓝 (inner ℂ w e)) :=
    (he w).comp hσ.tendsto_atTop
  have hdefect : Tendsto (fun n => D (τ n) - (Aₙ ∘ ι ∘ τ) n (E' (τ n))) atTop (𝓝 0) := by
    simpa only [D, Function.comp_apply, sub_self] using (tendsto_const_nhds (x := (0 : Electric dimen)))
  have hderiv (j : ℕ) : ‖(z j : ℂ) • H' j‖ ≤ b * R := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hza j)]
    exact mul_le_mul (hz j).2 (hH j) (norm_nonneg _) (ha.le.trans hab)
  have hflux : d = A e := constitutive_limit_of_moving_cellCorrectors
    (k := k ∘ τ) (Aₙ ∘ ι ∘ τ) A (fun n => hsa _) hsA (H' ∘ τ) (E' ∘ τ) (D ∘ τ)
    (fun n => (z (τ n) : ℂ) • H' (τ n))
    (fun n => ⟨fun q => (pair_closed (hza _).ne' (hpair' _) q).choose, (hpair' _).1⟩)
    (fun n => (hpair' _).2) (fun n => (hn _).le) (fun n => hderiv _) hdefect htE hd
    (hcorr (ι ∘ τ) (hι.tendsto_atTop.comp hτ) (k ∘ τ) (fun n => hk _))
  have hpair₀ : Pair p.1 A p.2 B e := by
    exact ⟨hflux ▸ codifferential_limit_moving ht₁ hd htB (fun n => (hpair' _).1),
      exterior_limit_moving ht₁ ht₂ htE htB (fun n => (hpair' _).2)⟩
  have hBzero := (hex p.1 hp.1 p.2 hp.2 B e hpair₀).1
  have hposlimit := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := 2 * m))
    (ht₂.mul (htB.norm.pow 2)) (fun n => hlow (τ n))
  rw [hBzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hposlimit
  linarith

end MaxwellND.Cell
