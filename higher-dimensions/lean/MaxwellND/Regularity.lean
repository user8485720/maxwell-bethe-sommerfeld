import MaxwellND.Cell
import Mathlib.Analysis.Normed.Group.Tannery

/-! # First Sobolev estimates for the actual weak Maxwell cell equations -/

noncomputable section

namespace MaxwellND.Cell

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexConjugate

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000

variable {n : ℕ}

/-- One square-summable derivative in each fractional cell coordinate. -/
def CellH1 {H : Type*} [NormedAddCommGroup H] (u : lp (fun _ : Lattice n => H) 2) : Prop :=
  ∀ j : Fin n, Summable (fun m : Lattice n => (m j : ℝ)^2 * ‖u m‖^2)

private theorem mode_sq_sum {ι H : Type*} [NormedAddCommGroup H]
    (u : lp (fun _ : ι => H) 2) : HasSum (fun m => ‖u m‖^2) (‖u‖^2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) u

private theorem wave_coord_sq (k : Symbol.Wavevector n) (j : Fin n) (m : Lattice n) :
    (m j : ℝ)^2 ≤ (2/(2*Real.pi)^2) * (Symbol.normSq (wave k m) + (k j)^2) := by
  have hπ : 0 < (2*Real.pi)^2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hπ]
  have hle : (wave k m j)^2 ≤ Symbol.normSq (wave k m) :=
    Finset.single_le_sum (s := Finset.univ) (f := fun i => (wave k m i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hdist : (wave k m j - k j)^2 ≤ 2*((wave k m j)^2 + (k j)^2) := by
    nlinarith only [sq_nonneg (wave k m j + k j)]
  have hdiff : wave k m j - k j = 2*Real.pi*(m j : ℝ) := by unfold wave; ring
  rw [hdiff] at hdist
  linarith only [hdist, hle]

private theorem cellH1_of_wave_moment {H : Type*} [NormedAddCommGroup H]
    (k : Symbol.Wavevector n) (u : lp (fun _ : Lattice n => H) 2)
    (h : Summable (fun m : Lattice n => Symbol.normSq (wave k m) * ‖u m‖^2)) :
    CellH1 u := by
  intro j
  have hs := (h.add ((mode_sq_sum u).summable.mul_left ((k j)^2))).mul_left (2/(2*Real.pi)^2)
  apply hs.of_nonneg_of_le (fun _ => by positivity)
  intro m
  have hm := mul_le_mul_of_nonneg_right (wave_coord_sq k j m) (sq_nonneg ‖u m‖)
  simpa only [add_mul, mul_assoc] using hm

/-- The distributional codifferential controls all first derivatives of a
closed magnetic two-form, with no regularity requirement on the material. -/
theorem magnetic_H1_of_closed {k : Symbol.Wavevector n} {B : Magnetic n} {D : Electric n}
    (hB : Closed k B) (hD : Codifferential k B D) : CellH1 B := by
  apply cellH1_of_wave_moment k
  exact ((mode_sq_sum D).summable.mul_left 2).congr (fun m => (closed_energy_at hB hD m).symm)

private abbrev electricKernelAt (q : Symbol.Wavevector n) := (exteriorMode q).ker

private theorem longitudinal_of_orthogonal (q : Symbol.Wavevector n) (E : ElectricMode n)
    (hE : E ∈ (electricKernelAt q)ᗮ) : Symbol.longitudinal q (fun i => E i) = 0 := by
  let Q : ElectricMode n := WithLp.toLp 2 (Symbol.component q)
  have hQ : Q ∈ electricKernelAt q := by
    apply LinearMap.mem_ker.mpr
    apply PiLp.ext
    rintro ⟨i,j⟩
    change Complex.I * (Symbol.component q i * Symbol.component q j -
      Symbol.component q j * Symbol.component q i) = 0
    ring
  have h := (Submodule.mem_orthogonal _ _).mp hE Q hQ
  rw [PiLp.inner_apply] at h
  change (∑ i, inner ℂ (Symbol.component q i) (E i)) = 0 at h
  simpa only [RCLike.inner_apply', Symbol.component, Complex.conj_ofReal, Symbol.longitudinal] using h

private theorem exterior_energy_of_orthogonal (q : Symbol.Wavevector n) (E : ElectricMode n)
    (hE : E ∈ (electricKernelAt q)ᗮ) :
    2 * Symbol.normSq q * ‖E‖^2 = ‖exteriorMode q E‖^2 := by
  let B := exteriorMode q E
  have hB : Alternating B := (Symbol.dElectric q E).property
  have hmode : codifferentialMode q B = (Symbol.normSq q : ℂ) • E := by
    apply PiLp.ext
    intro j
    exact Symbol.electric_delta_d_of_transverse q E (longitudinal_of_orthogonal q E hE) j
  have h := mode_green q B E hB
  change inner ℂ B B = 2 * inner ℂ (codifferentialMode q B) E at h
  rw [hmode, inner_smul_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hr := congrArg Complex.re h
  symm
  simpa [← Complex.ofReal_pow, Complex.mul_re, mul_assoc] using hr

/-- The Fourier-mode orthogonal projection onto the curl-free electric
components, including the entire mode when the shifted wavevector is zero. -/
def electricKernelPart (k : Symbol.Wavevector n) (E : Electric n) : Electric n :=
  ⟨fun m => (electricKernelAt (wave k m)).starProjection (E m), by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m =>
      pow_le_pow_left₀ (norm_nonneg _) ((electricKernelAt (wave k m)).norm_starProjection_apply_le (E m)) 2)
      (mode_sq_sum E).summable⟩

/-- The transverse part of the electric field is the complementary projection
on each Fourier mode. -/
def electricTransversePart (k : Symbol.Wavevector n) (E : Electric n) : Electric n :=
  E - electricKernelPart k E

theorem electricKernelPart_exterior (k : Symbol.Wavevector n) (E : Electric n) :
    Exterior k (electricKernelPart k E) 0 := by
  intro m
  exact LinearMap.mem_ker.mp ((electricKernelAt _).starProjection_apply_mem (E m))

private theorem electricTransversePart_orthogonal (k : Symbol.Wavevector n) (E : Electric n)
    (m : Lattice n) : electricTransversePart k E m ∈ (electricKernelAt (wave k m))ᗮ := by
  change E m - (electricKernelAt (wave k m)).starProjection (E m) ∈ _
  rw [← Submodule.starProjection_orthogonal_val]
  exact ((electricKernelAt (wave k m))ᗮ).starProjection_apply_mem (E m)

/-- The actual weak exterior graph gives first derivatives of the transverse
electric component, without any smoothness assumption on the fields. -/
theorem electricTransversePart_H1 {k : Symbol.Wavevector n} {E : Electric n} {C : Magnetic n}
    (h : Exterior k E C) : CellH1 (electricTransversePart k E) := by
  apply cellH1_of_wave_moment k
  apply ((mode_sq_sum C).summable.mul_left (1/2 : ℝ)).congr
  intro m
  have he := exterior_energy_of_orthogonal (wave k m) (electricTransversePart k E m)
    (electricTransversePart_orthogonal k E m)
  have hex : exteriorMode (wave k m) (electricTransversePart k E m) = C m := by
    change exteriorMode (wave k m) (E m - electricKernelPart k E m) = C m
    rw [map_sub, h m, electricKernelPart_exterior k E m]
    exact sub_zero _
  rw [hex] at he
  linarith only [he]

theorem magnetic_H1_of_pair {k : Symbol.Wavevector n} {A : Electric n →L[ℂ] Electric n}
    {z : ℝ} {B : Magnetic n} {E : Electric n} (hz : z ≠ 0) (h : Pair k A z B E) :
    CellH1 B :=
  magnetic_H1_of_closed (pair_closed hz h) h.1

end MaxwellND.Cell
