import MaxwellND.Cell

/-!
# Collar localization for the periodic first-order pair

The localized electric and magnetic maps are certified by their actual scalar
action under the unit-torus Fourier synthesis. The product rules on the full
graphs and the pointwise commutator estimates are supplied by the cutoff
construction. This module derives material intertwining, the dimension-dependent
iteration, and the residual of the interior pair.
-/

noncomputable section
namespace MaxwellND.Cell

open MeasureTheory
open scoped ENNReal

local instance collarUnitCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {n : ℕ}

private abbrev electricFourier (n : ℕ) := cellFourier n (Fin n)
private abbrev magneticFourier (n : ℕ) := cellFourier n (Fin n × Fin n)

private theorem magneticFourier_alternating_ae {B : Magnetic n}
    (hB : ∀ m, Alternating (B m)) : ∀ᵐ x ∂volume, Alternating (magneticFourier n B x) := by
  let g (p : Fin n × Fin n) : TorusScalar n :=
    ((Lp.memLp (magneticFourier n B)).eval_piLp p).toLp (fun x => magneticFourier n B x p)
  have hg (p : Fin n × Fin n) : g p =ᵐ[volume] fun x => magneticFourier n B x p :=
    MemLp.coeFn_toLp _
  have hcoef (p : Fin n × Fin n) (m : Lattice n) : (scalarFourier n).symm (g p) m = B m p := by
    change (UnitAddTorus.mFourierBasis (d := Fin n)).repr (g p) m = _
    rw [UnitAddTorus.mFourierBasis_repr, ← (magneticFourier n).symm_apply_apply B,
      cellFourier_symm_apply]
    apply integral_congr_ae
    filter_upwards [hg p] with x hx
    change UnitAddTorus.mFourier (-m) x • g p x =
      UnitAddTorus.mFourier (-m) x • magneticFourier n B x p
    rw [hx]
  have hp (i j : Fin n) : g (j,i) = -g (i,j) := by
    apply (scalarFourier n).symm.injective
    rw [map_neg]
    ext m
    change (scalarFourier n).symm (g (j,i)) m = -(scalarFourier n).symm (g (i,j)) m
    rw [hcoef, hcoef, hB m i j]
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  filter_upwards [hg (j,i), hg (i,j), Lp.coeFn_neg (g (i,j))] with x hx hy hz
  change magneticFourier n B x (j,i) = -magneticFourier n B x (i,j)
  rw [← hx, ← hy, hp, hz]
  rfl

private theorem alternating_of_magneticFourier_ae {B : Magnetic n}
    (h : ∀ᵐ x ∂volume, Alternating (magneticFourier n B x)) :
    ∀ m, Alternating (B m) := by
  intro m i j
  rw [← (magneticFourier n).symm_apply_apply B, cellFourier_symm_apply, cellFourier_symm_apply]
  simp only [UnitAddTorus.mFourierCoeff, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx i j, smul_neg]

/-- Physical scalar multiplication preserves the magnetic 2-form symmetry. -/
theorem alternating_of_scalar_action {a : Torus n → ℂ} {B W : Magnetic n}
    (hB : ∀ m, Alternating (B m))
    (hW : ∀ᵐ x ∂volume, magneticFourier n W x = a x • magneticFourier n B x) :
    ∀ m, Alternating (W m) := by
  apply alternating_of_magneticFourier_ae
  filter_upwards [hW, magneticFourier_alternating_ae hB] with x hw hb
  intro i j
  rw [hw, PiLp.smul_apply, PiLp.smul_apply, hb i j, smul_neg]

/-- A cutoff on torus forms, with Fourier realizations on both degrees. -/
structure TorusCutoff (n : ℕ) where
  χ : Torus n → ℝ
  e : Electric n →L[ℂ] Electric n
  b : Magnetic n →L[ℂ] Magnetic n
  e_ae : ∀ u, ∀ᵐ x ∂volume, electricFourier n (e u) x =
    (χ x : ℂ) • electricFourier n u x
  b_ae : ∀ u, ∀ᵐ x ∂volume, magneticFourier n (b u) x =
    (χ x : ℂ) • magneticFourier n u x

/-- A bounded commutator pair for a cutoff, with the exterior and
codifferential product rules on the full Fourier graphs. -/
structure CollarCommutator (k : Symbol.Wavevector n) (L : TorusCutoff n) where
  d : Electric n →L[ℂ] Magnetic n
  δ : Magnetic n →L[ℂ] Electric n
  exterior : ∀ {E C}, Exterior k E C → Exterior k (L.e E) (L.b C + d E)
  codifferential : ∀ {B D}, Codifferential k B D → Codifferential k (L.b B) (L.e D + δ B)

theorem TorusCutoff.b_alternating (L : TorusCutoff n) {B : Magnetic n}
    (hB : ∀ m, Alternating (B m)) : ∀ m, Alternating (L.b B m) :=
  alternating_of_scalar_action hB (L.b_ae B)

theorem TorusCutoff.complement_b_alternating (L : TorusCutoff n) {B : Magnetic n}
    (hB : ∀ m, Alternating (B m)) : ∀ m, Alternating ((B - L.b B) m) := by
  intro m i j
  change B m (j,i) - L.b B m (j,i) = -(B m (i,j) - L.b B m (i,j))
  rw [hB m i j, L.b_alternating hB m i j]
  ring

theorem TorusCutoff.e_norm_le (L : TorusCutoff n)
    (h : ∀ᵐ x ∂volume, |L.χ x| ≤ 1) (u : Electric n) : ‖L.e u‖ ≤ ‖u‖ := by
  rw [← (electricFourier n).norm_map (L.e u), ← (electricFourier n).norm_map u]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [L.e_ae u, h] with x hx hh
  rw [hx, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (norm_nonneg _)

theorem TorusCutoff.b_norm_le (L : TorusCutoff n)
    (h : ∀ᵐ x ∂volume, |L.χ x| ≤ 1) (u : Magnetic n) : ‖L.b u‖ ≤ ‖u‖ := by
  rw [← (magneticFourier n).norm_map (L.b u), ← (magneticFourier n).norm_map u]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [L.b_ae u, h] with x hx hh
  rw [hx, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (norm_nonneg _)

theorem TorusCutoff.e_norm_le_next (L K : TorusCutoff n)
    (h : ∀ᵐ x ∂volume, |L.χ x| ≤ |K.χ x|) (u : Electric n) : ‖L.e u‖ ≤ ‖K.e u‖ := by
  rw [← (electricFourier n).norm_map (L.e u), ← (electricFourier n).norm_map (K.e u)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [L.e_ae u, K.e_ae u, h] with x hl hk hh
  rw [hl, hk, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

theorem TorusCutoff.b_norm_le_next (L K : TorusCutoff n)
    (h : ∀ᵐ x ∂volume, |L.χ x| ≤ |K.χ x|) (u : Magnetic n) : ‖L.b u‖ ≤ ‖K.b u‖ := by
  rw [← (magneticFourier n).norm_map (L.b u), ← (magneticFourier n).norm_map (K.b u)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [L.b_ae u, K.b_ae u, h] with x hl hk hh
  rw [hl, hk, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

/-- Physical support agreement implies exact intertwining of the two materials. -/
theorem TorusCutoff.intertwines (L : TorusCutoff n) {a s : Torus n → ℝ}
    (ha : AEMeasurable a volume) (hs : AEMeasurable s volume) {M : ℝ}
    (hM : ∀ᵐ x ∂volume, |a x| ≤ M) (hS : ∀ᵐ x ∂volume, |s x| ≤ M)
    (hagree : ∀ᵐ x ∂volume, L.χ x ≠ 0 → a x = s x) (u : Electric n) :
    L.e (scalarMaterial a ha hM u) = scalarMaterial s hs hS (L.e u) := by
  apply (electricFourier n).injective
  apply Lp.ext
  filter_upwards [L.e_ae (scalarMaterial a ha hM u), L.e_ae u,
    scalarMaterial_ae a ha hM u, scalarMaterial_ae s hs hS (L.e u), hagree]
    with x h₁ h₂ h₃ h₄ h
  rw [h₁, h₃, h₄, h₂]
  by_cases hz : L.χ x = 0
  · simp [hz]
  · rw [h hz, smul_comm]

private theorem exterior_sub {k : Symbol.Wavevector n} {E F : Electric n} {B C : Magnetic n}
    (h : Exterior k E B) (h' : Exterior k F C) : Exterior k (E-F) (B-C) := by
  intro m
  change exteriorMode (wave k m) (E m - F m) = B m - C m
  rw [map_sub, h m, h' m]

private theorem codifferential_sub {k : Symbol.Wavevector n} {B C : Magnetic n} {E F : Electric n}
    (h : Codifferential k B E) (h' : Codifferential k C F) :
    Codifferential k (B-C) (E-F) := by
  intro m
  change codifferentialMode (wave k m) (B m - C m) = E m - F m
  rw [map_sub, h m, h' m]

/-- The symmetric first-order frequency normalization on the two full graphs. -/
def FrequencyPair (k : Symbol.Wavevector n) (A : Electric n →L[ℂ] Electric n)
    (ω : ℝ) (B : Magnetic n) (E : Electric n) : Prop :=
  Exterior k E ((ω : ℂ) • B) ∧ Codifferential k B ((ω : ℂ) • A E)

theorem FrequencyPair.alternating {k : Symbol.Wavevector n} {A : Electric n →L[ℂ] Electric n}
    {ω : ℝ} {B : Magnetic n} {E : Electric n} (hp : FrequencyPair k A ω B E)
    (hω : ω ≠ 0) : ∀ m, Alternating (B m) := by
  intro m i j
  obtain ⟨hAlt, _⟩ := exterior_closed hp.1 m
  have h := hAlt i j
  change (ω : ℂ) * B m (j,i) = -((ω : ℂ) * B m (i,j)) at h
  rw [← mul_neg] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hω) h

/-- The compressed seed estimate in physical frequency normalization. -/
def SeedEstimate (k : Symbol.Wavevector n) (S : Electric n →L[ℂ] Electric n)
    (ω gain : ℝ) : Prop :=
  ∀ B E C D, (∀ m, Alternating (B m)) → Exterior k E C → Codifferential k B D →
    ‖B‖ + ‖E‖ ≤ gain * (‖C - (ω : ℂ) • B‖ + ‖D - (ω : ℂ) • S E‖)

/-- A pointwise local commutator bound transfers to the electric and magnetic
Fourier norms. The pointwise estimates are stated for the measured physical
fields after synthesis, so they apply to weak graph fields. -/
theorem commutator_norm_le (L K : TorusCutoff n) {k : Symbol.Wavevector n}
    (R : CollarCommutator k L) (t : ℝ) (B : Magnetic n) (E : Electric n)
    (hd : ∀ᵐ x ∂volume, ‖magneticFourier n (R.d E) x‖ ≤ t * ‖electricFourier n (K.e E) x‖)
    (hδ : ∀ᵐ x ∂volume, ‖electricFourier n (R.δ B) x‖ ≤ t * ‖magneticFourier n (K.b B) x‖) :
    ‖R.d E‖ + ‖R.δ B‖ ≤ t * (‖K.b B‖ + ‖K.e E‖) := by
  have he : ‖R.d E‖ ≤ t * ‖K.e E‖ := by
    rw [← (magneticFourier n).norm_map (R.d E), ← (electricFourier n).norm_map (K.e E)]
    exact Lp.norm_le_mul_norm_of_ae_le_mul hd
  have hb : ‖R.δ B‖ ≤ t * ‖K.b B‖ := by
    rw [← (electricFourier n).norm_map (R.δ B), ← (magneticFourier n).norm_map (K.b B)]
    exact Lp.norm_le_mul_norm_of_ae_le_mul hδ
  linarith

/-- A positive pair of the sharp composite loses at most order \(N^{-n}\) of
its norm under the complementary interior cutoff. The exterior and
codifferential defects are of order \(N^{1/2-n}\). The seed estimate is for
the compressed seed and one takes \(2n\) nested cutoff steps. -/
theorem localize_frequency_pair {a s : Torus n → ℝ}
    (ha : AEMeasurable a volume) (hs : AEMeasurable s volume) {M : ℝ}
    (hM : ∀ᵐ x ∂volume, |a x| ≤ M) (hS : ∀ᵐ x ∂volume, |s x| ≤ M)
    {k : Symbol.Wavevector n} {N K D ω : ℝ} (hN : 0 < N) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (L : ℕ → TorusCutoff n) (R : ∀ j, CollarCommutator k (L j))
    (hsupp : ∀ j, ∀ᵐ x ∂volume, (L j).χ x ≠ 0 → a x = s x)
    (houter : ∀ᵐ x ∂volume, |(L (2*n+1)).χ x| ≤ 1)
    (hmono : ∀ᵐ x ∂volume, |(L 0).χ x| ≤ |(L 1).χ x|)
    {B : Magnetic n} {E : Electric n} (hnorm : ‖B‖ + ‖E‖ ≤ 1)
    (hp : FrequencyPair k (scalarMaterial a ha hM) ω B E)
    (hω : ω ≠ 0)
    (hseed : SeedEstimate k (scalarMaterial s hs hS) ω (K/N))
    (hd : ∀ j ≤ 2*n, ∀ᵐ x ∂volume,
      ‖magneticFourier n ((R j).d E) x‖ ≤ D * Real.sqrt N * ‖electricFourier n ((L (j+1)).e E) x‖)
    (hδ : ∀ j ≤ 2*n, ∀ᵐ x ∂volume,
      ‖electricFourier n ((R j).δ B) x‖ ≤ D * Real.sqrt N * ‖magneticFourier n ((L (j+1)).b B) x‖) :
    let U := B - (L 0).b B
    let V := E - (L 0).e E
    Exterior k V ((ω : ℂ) • U - (R 0).d E) ∧
      Codifferential k U ((ω : ℂ) • scalarMaterial a ha hM V - (R 0).δ B) ∧
      ‖B-U‖ + ‖E-V‖ ≤ (K*D)^(2*n) / N^n ∧
      ‖(R 0).d E‖ + ‖(R 0).δ B‖ ≤ (D * (K*D)^(2*n)) * Real.sqrt N / N^n := by
  dsimp only
  let mass (j : ℕ) := ‖(L (j+1)).b B‖ + ‖(L (j+1)).e E‖
  have hstep (j : ℕ) (hj : j < 2*n) :
      mass j ≤ (K*D / Real.sqrt N) * mass (j+1) := by
    let i := j+1
    have hi : i ≤ 2*n := Nat.succ_le_of_lt hj
    have he := (R i).exterior hp.1
    have hb := (R i).codifferential hp.2
    rw [map_smul] at he hb
    rw [(L i).intertwines ha hs hM hS (hsupp i) E] at hb
    have hloc := hseed ((L i).b B) ((L i).e E) _ _
      ((L i).b_alternating (hp.alternating hω)) he hb
    simp only [add_sub_cancel_left] at hloc
    have herr := commutator_norm_le (L i) (L (i+1)) (R i)
      (D * Real.sqrt N) B E (hd i hi) (hδ i hi)
    have hgain : K/N * (D * Real.sqrt N) = K*D / Real.sqrt N := by
      have hh : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 hN).ne'
      field_simp [hN.ne', hh]
      rw [Real.sq_sqrt hN.le]
      ring
    calc
      mass j ≤ (K/N) * (‖(R i).d E‖ + ‖(R i).δ B‖) := hloc
      _ ≤ (K/N) * ((D * Real.sqrt N) * mass (j+1)) :=
        mul_le_mul_of_nonneg_left herr (div_nonneg hK hN.le)
      _ = _ := by rw [← mul_assoc, hgain]
  have hnout : mass (2*n) ≤ 1 :=
    (add_le_add ((L (2*n+1)).b_norm_le houter B) ((L (2*n+1)).e_norm_le houter E)).trans hnorm
  have hres := commutator_norm_le (L 0) (L 1) (R 0) (D * Real.sqrt N) B E
    (hd 0 (Nat.zero_le _)) (hδ 0 (Nat.zero_le _))
  obtain ⟨hmass,herr⟩ := MaxwellND.collar_mass_and_residual n mass hN
    (mul_nonneg hK hD) hD hstep hnout hres
  have he := exterior_sub hp.1 ((R 0).exterior hp.1)
  have hb := codifferential_sub hp.2 ((R 0).codifferential hp.2)
  rw [map_smul] at he hb
  rw [(L 0).intertwines ha ha hM hM (Filter.Eventually.of_forall fun _ _ => rfl) E] at hb
  refine ⟨?_,?_,?_,herr⟩
  · simpa only [smul_sub, sub_add_eq_sub_sub] using he
  · simpa only [map_sub, smul_sub, sub_add_eq_sub_sub] using hb
  · rw [sub_sub_cancel, sub_sub_cancel]
    exact (add_le_add ((L 0).b_norm_le_next (L 1) hmono B)
      ((L 0).e_norm_le_next (L 1) hmono E)).trans hmass


section FourierCore
open Filter
open scoped Topology

private abbrev Sequence (ι X : Type*) [NormedAddCommGroup X] :=
  lp (fun _ : ι => X) 2

private def evaluation {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (j : ι) :
    Sequence ι X →L[ℂ] X :=
  LinearMap.mkContinuous (⟨⟨fun u => u j, fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
    Sequence ι X →ₗ[ℂ] X) 1 (fun u => by
      simpa using lp.norm_apply_le_norm (by norm_num) u j)

private def ModeGraph {ι X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (A : ι → X →L[ℂ] Y)
    (u : Sequence ι X) (v : Sequence ι Y) : Prop :=
  ∀ j, A j (u j) = v j

private theorem isClosed_modeGraph {ι X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (A : ι → X →L[ℂ] Y) :
    IsClosed {p : Sequence ι X × Sequence ι Y | ModeGraph A p.1 p.2} := by
  change IsClosed {p : Sequence ι X × Sequence ι Y |
    ∀ j, A j (evaluation j p.1) = evaluation j p.2}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun j => isClosed_eq
    (((A j).comp (evaluation j)).continuous.comp continuous_fst)
    ((evaluation j).continuous.comp continuous_snd)

private theorem modeGraph_transfer {ι X Y : Type*} [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (A A' : ι → X →L[ℂ] Y) (P : Sequence ι X →L[ℂ] Sequence ι X)
    (Q : Sequence ι Y →L[ℂ] Sequence ι Y) (R : Sequence ι X →L[ℂ] Sequence ι Y)
    (hmode : ∀ j v, ModeGraph A' (P (lp.single 2 j v))
      (Q (lp.single 2 j (A j v)) + R (lp.single 2 j v)))
    {u : Sequence ι X} {v : Sequence ι Y} (h : ModeGraph A u v) :
    ModeGraph A' (P u) (Q v + R u) := by
  let U (j : ι) : Sequence ι X := lp.single 2 j (u j)
  let V (j : ι) : Sequence ι Y := lp.single 2 j (v j)
  have hU : Tendsto (fun s : Finset ι => ∑ j ∈ s, U j) atTop (𝓝 u) :=
    lp.hasSum_single (p := 2) (by norm_num) u
  have hV : Tendsto (fun s : Finset ι => ∑ j ∈ s, V j) atTop (𝓝 v) :=
    lp.hasSum_single (p := 2) (by norm_num) v
  have hUV (j : ι) : ModeGraph A' (P (U j)) (Q (V j) + R (U j)) := by
    have he : V j = (lp.single 2 j (A j (u j)) : Sequence ι Y) := by
      exact congrArg (fun y : Y => (lp.single 2 j y : Sequence ι Y)) (h j).symm
    rw [he]
    exact hmode j (u j)
  have hsum (s : Finset ι) : ModeGraph A' (P (∑ j ∈ s, U j))
      (Q (∑ j ∈ s, V j) + R (∑ j ∈ s, U j)) := by
    intro i
    simp only [map_sum, ← Finset.sum_add_distrib, lp.coeFn_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hUV j i
  have hl : Tendsto (fun s : Finset ι =>
      (P (∑ j ∈ s, U j), Q (∑ j ∈ s, V j) + R (∑ j ∈ s, U j))) atTop
      (𝓝 (P u, Q v + R u)) :=
    ((P.continuous.tendsto u).comp hU).prodMk_nhds
      (((Q.continuous.tendsto v).comp hV).add ((R.continuous.tendsto u).comp hU))
  exact (isClosed_modeGraph A').mem_of_tendsto hl
    (Eventually.of_forall hsum)

/-- The exterior cutoff/gauge rule on plane waves suffices for arbitrary
\(L^2\) electric fields on the full weak graph. Momentum may change. -/
theorem exterior_transfer_from_modes (k k' : Symbol.Wavevector n)
    (P : Electric n →L[ℂ] Electric n) (Q : Magnetic n →L[ℂ] Magnetic n)
    (R : Electric n →L[ℂ] Magnetic n)
    (hmode : ∀ j u, Exterior k' (P (lp.single 2 j u))
      (Q (lp.single 2 j (exteriorMode (wave k j) u)) + R (lp.single 2 j u)))
    {u : Electric n} {v : Magnetic n} (h : Exterior k u v) :
    Exterior k' (P u) (Q v + R u) :=
  modeGraph_transfer (fun i => (exteriorMode (wave k i)).toContinuousLinearMap)
    (fun i => (exteriorMode (wave k' i)).toContinuousLinearMap) P Q R hmode h

/-- The codifferential cutoff/gauge rule on plane waves suffices for
arbitrary \(L^2\) magnetic fields on the full weak graph. -/
theorem codifferential_transfer_from_modes (k k' : Symbol.Wavevector n)
    (P : Magnetic n →L[ℂ] Magnetic n) (Q : Electric n →L[ℂ] Electric n)
    (R : Magnetic n →L[ℂ] Electric n)
    (hmode : ∀ j u, Codifferential k' (P (lp.single 2 j u))
      (Q (lp.single 2 j (codifferentialMode (wave k j) u)) + R (lp.single 2 j u)))
    {u : Magnetic n} {v : Electric n} (h : Codifferential k u v) :
    Codifferential k' (P u) (Q v + R u) :=
  modeGraph_transfer (fun i => (codifferentialMode (wave k i)).toContinuousLinearMap)
    (fun i => (codifferentialMode (wave k' i)).toContinuousLinearMap) P Q R hmode h

end FourierCore

/-- Fourier realizations of multiplication by the same measurable unit phase
on electric and magnetic torus fields. The graph transfer additionally
requires support in the interior of a cell. -/
structure UnitaryCellPhase (n : ℕ) where
  phase : Torus n → ℂ
  e : Electric n →L[ℂ] Electric n
  b : Magnetic n →L[ℂ] Magnetic n
  unit : ∀ᵐ x ∂volume, ‖phase x‖ = 1
  e_ae : ∀ u, ∀ᵐ x ∂volume, electricFourier n (e u) x =
    phase x • electricFourier n u x
  b_ae : ∀ u, ∀ᵐ x ∂volume, magneticFourier n (b u) x =
    phase x • magneticFourier n u x

theorem UnitaryCellPhase.b_alternating (P : UnitaryCellPhase n) {B : Magnetic n}
    (hB : ∀ m, Alternating (B m)) : ∀ m, Alternating (P.b B m) :=
  alternating_of_scalar_action hB (P.b_ae B)

private theorem phase_norm {ι : Type*} [Fintype ι] (P : UnitaryCellPhase n)
    (u v : TorusField n ι) (h : ∀ᵐ x ∂volume, u x = P.phase x • v x) :
    ‖u‖ = ‖v‖ := by
  have hnorm : ∀ᵐ x ∂volume, ‖u x‖ = ‖v x‖ := by
    filter_upwards [P.unit,h] with x hu hx
    rw [hx, norm_smul, hu, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hnorm.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (hnorm.mono fun _ h => h.ge))

theorem UnitaryCellPhase.norm_e (P : UnitaryCellPhase n) (u : Electric n) :
    ‖P.e u‖ = ‖u‖ := by
  rw [← (electricFourier n).norm_map (P.e u), ← (electricFourier n).norm_map u]
  exact phase_norm P _ _ (P.e_ae u)

theorem UnitaryCellPhase.norm_b (P : UnitaryCellPhase n) (u : Magnetic n) :
    ‖P.b u‖ = ‖u‖ := by
  rw [← (magneticFourier n).norm_map (P.b u), ← (magneticFourier n).norm_map u]
  exact phase_norm P _ _ (P.b_ae u)

theorem UnitaryCellPhase.commutes (P : UnitaryCellPhase n) {a : Torus n → ℝ}
    (ha : AEMeasurable a volume) {M : ℝ} (hM : ∀ᵐ x ∂volume, |a x| ≤ M)
    (u : Electric n) : P.e (scalarMaterial a ha hM u) = scalarMaterial a ha hM (P.e u) := by
  apply (electricFourier n).injective
  apply Lp.ext
  filter_upwards [P.e_ae (scalarMaterial a ha hM u), scalarMaterial_ae a ha hM u,
    scalarMaterial_ae a ha hM (P.e u), P.e_ae u] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, smul_comm]

/-- A certified gauge transfer of the localized graphs produces a periodic
quasimode with the same defect bound. The residuals and the retained mass
are measured in the actual torus norms. -/
theorem periodic_quasimode_of_interior_phase (P : UnitaryCellPhase n)
    {a : Torus n → ℝ} (ha : AEMeasurable a volume) {M : ℝ}
    (hM : ∀ᵐ x ∂volume, |a x| ≤ M) (ω : ℝ)
    (B U f : Magnetic n) (E V g : Electric n)
    (hE : Exterior 0 (P.e V) (P.b ((ω : ℂ) • U - f)))
    (hB : Codifferential 0 (P.b U) (P.e ((ω : ℂ) • scalarMaterial a ha hM V - g)))
    {η ρ : ℝ} (hnorm : ‖B‖ + ‖E‖ = 1)
    (hloss : ‖B-U‖ + ‖E-V‖ ≤ η) (herr : ‖f‖ + ‖g‖ ≤ ρ) :
    Exterior 0 (P.e V) ((ω : ℂ) • P.b U - P.b f) ∧
    Codifferential 0 (P.b U) ((ω : ℂ) • scalarMaterial a ha hM (P.e V) - P.e g) ∧
    1 - η ≤ ‖P.b U‖ + ‖P.e V‖ ∧ ‖P.b f‖ + ‖P.e g‖ ≤ ρ := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [map_sub,map_smul] using hE
  · simpa only [map_sub,map_smul,P.commutes ha hM V] using hB
  · rw [P.norm_b,P.norm_e]
    have hb : ‖B‖ ≤ ‖B-U‖ + ‖U‖ := by
      simpa only [sub_add_cancel] using norm_add_le (B-U) U
    have he : ‖E‖ ≤ ‖E-V‖ + ‖V‖ := by
      simpa only [sub_add_cancel] using norm_add_le (E-V) V
    linarith
  · simpa only [P.norm_b,P.norm_e] using herr

end MaxwellND.Cell
