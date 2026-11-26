import MaxwellND.Symbol
import MaxwellND.Insertion

/-!
# Periodic Maxwell fibers on ordered Fourier coefficients

On the unit cell the mode at lattice index \(m\) has wavevector \(2\pi m+k\).
The magnetic norm uses all ordered pairs. The cell Green identity therefore
carries a factor of two.
-/

noncomputable section
namespace MaxwellND.Cell

open scoped BigOperators ComplexConjugate InnerProductSpace

abbrev Lattice (n : ℕ) := Fin n → ℤ
abbrev ElectricMode (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev MagneticMode (n : ℕ) := EuclideanSpace ℂ (Fin n × Fin n)
abbrev Electric (n : ℕ) := lp (fun _ : Lattice n => ElectricMode n) 2
abbrev Magnetic (n : ℕ) := lp (fun _ : Lattice n => MagneticMode n) 2

variable {n : ℕ}

def wave (k : Symbol.Wavevector n) (m : Lattice n) : Symbol.Wavevector n :=
  fun i => 2 * Real.pi * (m i : ℝ) + k i

def exteriorMode (q : Symbol.Wavevector n) : ElectricMode n →ₗ[ℂ] MagneticMode n where
  toFun E := WithLp.toLp 2 fun ij =>
    Complex.I * (Symbol.component q ij.1 * E ij.2 - Symbol.component q ij.2 * E ij.1)
  map_add' E F := by
    apply PiLp.ext
    rintro ⟨i,j⟩
    change Complex.I * (Symbol.component q i * (E j + F j) -
      Symbol.component q j * (E i + F i)) = _
    change _ = Complex.I * (Symbol.component q i * E j - Symbol.component q j * E i) +
      Complex.I * (Symbol.component q i * F j - Symbol.component q j * F i)
    ring
  map_smul' a E := by
    apply PiLp.ext
    rintro ⟨i,j⟩
    change Complex.I * (Symbol.component q i * (a * E j) -
      Symbol.component q j * (a * E i)) = a * (Complex.I * (Symbol.component q i * E j - Symbol.component q j * E i))
    ring

def codifferentialMode (q : Symbol.Wavevector n) : MagneticMode n →ₗ[ℂ] ElectricMode n where
  toFun B := WithLp.toLp 2 fun j => -Complex.I * ∑ i, Symbol.component q i * B (i,j)
  map_add' B C := by
    apply PiLp.ext
    intro j
    change -Complex.I * (∑ i, Symbol.component q i * (B (i,j) + C (i,j))) =
      -Complex.I * (∑ i, Symbol.component q i * B (i,j)) +
      -Complex.I * (∑ i, Symbol.component q i * C (i,j))
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' a B := by
    apply PiLp.ext
    intro j
    change -Complex.I * (∑ i, Symbol.component q i * (a * B (i,j))) =
      a * (-Complex.I * ∑ i, Symbol.component q i * B (i,j))
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def Alternating (B : MagneticMode n) : Prop := ∀ i j, B (j,i) = -B (i,j)

def asSymbol (B : MagneticMode n) (hB : Alternating B) : Symbol.Magnetic n :=
  ⟨fun i j => B (i,j), hB⟩

/-- Full electric exterior-derivative graph, including the electric kernel. -/
def Exterior (k : Symbol.Wavevector n) (E : Electric n) (C : Magnetic n) : Prop :=
  ∀ m, exteriorMode (wave k m) (E m) = C m

/-- Full magnetic codifferential graph on ordered coefficient matrices. -/
def Codifferential (k : Symbol.Wavevector n) (B : Magnetic n) (D : Electric n) : Prop :=
  ∀ m, codifferentialMode (wave k m) (B m) = D m

/-- Closed magnetic forms, including every alternating mode with wavevector zero. -/
def Closed (k : Symbol.Wavevector n) (B : Magnetic n) : Prop :=
  ∀ m, ∃ hB : Alternating (B m),
    ∀ i j l, Symbol.dMagnetic (wave k m) (asSymbol (B m) hB) i j l = 0

/-- The two full graph equations at magnetic energy \(z\). -/
def Pair (k : Symbol.Wavevector n) (A : Electric n →L[ℂ] Electric n) (z : ℝ)
    (B : Magnetic n) (E : Electric n) : Prop :=
  Codifferential k B (A E) ∧ Exterior k E ((z : ℂ) • B)

theorem exterior_closed {k : Symbol.Wavevector n} {E : Electric n} {B : Magnetic n}
    (h : Exterior k E B) : Closed k B := by
  intro m
  rw [← h m]
  exact ⟨(Symbol.dElectric (wave k m) (E m)).property,
    Symbol.magnetic_d_dElectric (wave k m) (E m)⟩

theorem pair_closed {k : Symbol.Wavevector n} {A : Electric n →L[ℂ] Electric n} {z : ℝ}
    {B : Magnetic n} {E : Electric n} (hz : z ≠ 0) (h : Pair k A z B E) : Closed k B := by
  have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz
  have hscaled : Exterior k ((z : ℂ)⁻¹ • E) B := by
    intro m
    change exteriorMode (wave k m) ((z : ℂ)⁻¹ • E m) = B m
    rw [map_smul, h.2 m]
    exact inv_smul_smul₀ hz' (B m)
  exact exterior_closed hscaled

private theorem conj_component (q : Symbol.Wavevector n) (j : Fin n) :
    conj (Symbol.component q j) = Symbol.component q j := by simp [Symbol.component]

/-- The one-mode Green identity with ordered-pair magnetic norm. -/
theorem mode_green (q : Symbol.Wavevector n) (B : MagneticMode n) (E : ElectricMode n)
    (hB : Alternating B) :
    inner ℂ B (exteriorMode q E) = 2 * inner ℂ (codifferentialMode q B) E := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, RCLike.inner_apply']
  change (∑ i, ∑ j, conj (B (i,j)) *
      (Complex.I * (Symbol.component q i * E j - Symbol.component q j * E i))) =
    2 * ∑ j, conj (-Complex.I * ∑ i, Symbol.component q i * B (i,j)) * E j
  let f (i j : Fin n) : ℂ := conj (B (i,j)) * (Complex.I * (Symbol.component q i * E j))
  have hleft : (∑ i, ∑ j, conj (B (i,j)) *
      (Complex.I * (Symbol.component q i * E j - Symbol.component q j * E i))) =
      (∑ i, ∑ j, f i j) + ∑ j, ∑ i, f i j := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have hnegative : (∑ i, ∑ j, conj (B (i,j)) *
        (Complex.I * (Symbol.component q j * E i))) = -(∑ j, ∑ i, f i j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [f]
      rw [hB i j, map_neg, neg_mul]
    rw [hnegative, sub_neg_eq_add]
  rw [hleft]
  have hswap : (∑ i, ∑ j, f i j) = ∑ j, ∑ i, f i j := Finset.sum_comm
  rw [hswap]
  simp only [map_neg, map_mul, map_sum, Complex.conj_I, neg_neg, conj_component,
    Finset.mul_sum, Finset.sum_mul]
  rw [← two_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by dsimp [f]; ring

theorem green {k : Symbol.Wavevector n} {B C : Magnetic n} {E D : Electric n}
    (hB : ∀ m, Alternating (B m)) (hC : Exterior k E C) (hD : Codifferential k B D) :
    inner ℂ B C = 2 * inner ℂ D E := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro m
  rw [← hC m, ← hD m]
  exact mode_green _ _ _ (hB m)

theorem closed_mode_energy (q : Symbol.Wavevector n) (B : MagneticMode n)
    (hB : Alternating B) (hc : ∀ i j l, Symbol.dMagnetic q (asSymbol B hB) i j l = 0) :
    Symbol.normSq q * ‖B‖ ^ 2 = 2 * ‖codifferentialMode q B‖ ^ 2 := by
  have hmode : exteriorMode q (codifferentialMode q B) = (Symbol.normSq q : ℂ) • B := by
    apply PiLp.ext
    rintro ⟨j,k⟩
    exact Symbol.magnetic_d_delta_of_closed q (asSymbol B hB) hc j k
  have hgreen := mode_green q B (codifferentialMode q B) hB
  rw [hmode, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hgreen
  have hr := congrArg Complex.re hgreen
  simpa [← Complex.ofReal_pow, Complex.mul_re] using hr

theorem closed_energy_at {k : Symbol.Wavevector n} {B : Magnetic n} {D : Electric n}
    (hB : Closed k B) (hD : Codifferential k B D) (m : Lattice n) :
    Symbol.normSq (wave k m) * ‖B m‖^2 = 2 * ‖D m‖^2 := by
  obtain ⟨ha,hc⟩ := hB m
  rw [← hD m]
  exact closed_mode_energy _ _ ha hc

theorem positive_pair_orthogonal {k : Symbol.Wavevector n}
    {A : Electric n →L[ℂ] Electric n}
    (hsym : (A : Electric n →ₗ[ℂ] Electric n).IsSymmetric)
    {B B' : Magnetic n} {E E' : Electric n} {z z' : ℝ} (hz : 0 < z) (hz' : 0 < z')
    (hne : z ≠ z') (h : Pair k A z B E) (h' : Pair k A z' B' E') :
    inner ℂ B B' = 0 := by
  have g₁ := green (fun m => ((pair_closed hz.ne' h) m).choose) h'.2 h.1
  have g₂ := green (fun m => ((pair_closed hz'.ne' h') m).choose) h.2 h'.1
  rw [inner_smul_right] at g₁ g₂
  have hg₂ := congrArg (fun w : ℂ => conj w) g₂
  simp only [map_mul, Complex.conj_ofReal, inner_conj_symm, map_ofNat] at hg₂
  have hs := hsym E E'
  change inner ℂ (A E) E' = inner ℂ E (A E') at hs
  rw [hs] at g₁
  have hzC : (z : ℂ) ≠ (z' : ℂ) := by exact_mod_cast hne
  apply (mul_eq_zero.mp (show ((z : ℂ) - (z' : ℂ)) * inner ℂ B B' = 0 by
    rw [sub_mul, hg₂, g₁, sub_self])).resolve_left (sub_ne_zero.mpr hzC)

theorem exterior_sum {k : Symbol.Wavevector n} {ι : Type*} [Fintype ι]
    (b : ι → ℂ) (E : ι → Electric n) (B : ι → Magnetic n)
    (h : ∀ i, Exterior k (E i) (B i)) :
    Exterior k (∑ i, b i • E i) (∑ i, b i • B i) := by
  intro m
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (b i • ·) (h i m)

theorem codifferential_sum {k : Symbol.Wavevector n} {ι : Type*} [Fintype ι]
    (b : ι → ℂ) (B : ι → Magnetic n) (E : ι → Electric n)
    (h : ∀ i, Codifferential k (B i) (E i)) :
    Codifferential k (∑ i, b i • B i) (∑ i, b i • E i) := by
  intro m
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (b i • ·) (h i m)

/-- A cube of retained integer modes, with all ordered magnetic polarizations. -/
def cube (n J : ℕ) : Finset (Lattice n) :=
  Fintype.piFinset fun _ : Fin n => Finset.Icc (-(J : ℤ)) (J : ℤ)

@[simp] theorem card_cube (n J : ℕ) : (cube n J).card = (2*J+1)^n := by
  have h : (Finset.Icc (-(J : ℤ)) (J : ℤ)).card = 2*J+1 := by
    rw [Int.card_Icc]
    omega
  rw [cube, Fintype.card_piFinset_const, h]

private theorem wave_energy_outside_cube (J : ℕ) {m : Lattice n} (hm : m ∉ cube n J) :
    (2 * Real.pi * J)^2 ≤ Symbol.normSq (wave 0 m) := by
  have hj : ∃ j, ¬ m j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ) := by
    by_contra! hc
    exact hm (Fintype.mem_piFinset.2 hc)
  obtain ⟨j,hj⟩ := hj
  have hj' : (J : ℤ) ≤ |m j| := by
    by_contra! hb
    exact hj (Finset.mem_Icc.2 (abs_le.1 hb.le))
  have hcast : (J : ℝ) ≤ |(m j : ℝ)| := by exact_mod_cast hj'
  have habs : 2 * Real.pi * J ≤ |wave 0 m j| := by
    simp only [wave, Pi.zero_apply, add_zero, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left hcast (by positivity)
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Real.pi * J) habs 2
  rw [sq_abs] at hsq
  exact hsq.trans (Finset.single_le_sum (f := fun i => (wave 0 m i)^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j))

private theorem hasSum_norm_sq {ι H : Type*} [NormedAddCommGroup H]
    (u : lp (fun _ : ι => H) 2) :
    HasSum (fun j => ‖u j‖^2) (‖u‖^2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) u

theorem eq_zero_of_cube_zero (J : ℕ) {L : ℝ}
    (hL : 2*L < (2 * Real.pi * J)^2)
    {B : Magnetic n} {D : Electric n} (hB : Closed 0 B) (hD : Codifferential 0 B D)
    (hb : ‖D‖^2 ≤ L * ‖B‖^2) (hzero : ∀ m ∈ cube n J, B m = 0) : B = 0 := by
  have hpoint (m : Lattice n) :
      (2 * Real.pi * J)^2 * ‖B m‖^2 ≤ 2 * ‖D m‖^2 := by
    by_cases hm : m ∈ cube n J
    · simp [hzero m hm]
    · rw [← closed_energy_at hB hD]
      exact mul_le_mul_of_nonneg_right (wave_energy_outside_cube J hm) (sq_nonneg _)
  have hs := hasSum_le hpoint ((hasSum_norm_sq B).mul_left ((2 * Real.pi * J)^2))
    ((hasSum_norm_sq D).mul_left 2)
  by_contra hn
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hn)
  nlinarith [mul_lt_mul_of_pos_right hL hp]

/-- A derivative-energy estimate makes restriction to a finite Fourier cube
injective. This counts genuine mode coefficients in the periodic fiber. -/
theorem finrank_le_cube (J : ℕ) (S : Submodule ℂ (Magnetic n)) {L : ℝ}
    (hL : 2*L < (2 * Real.pi * J)^2)
    (hS : ∀ B ∈ S, ∃ D, Closed 0 B ∧ Codifferential 0 B D ∧ ‖D‖^2 ≤ L * ‖B‖^2) :
    FiniteDimensional ℂ S ∧ Module.finrank ℂ S ≤ (2*J+1)^n * n^2 := by
  let X := ↥(cube n J) × (Fin n × Fin n)
  let restrict : S →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun B ij => B.val ij.1.val ij.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective restrict := by
    apply LinearMap.ker_eq_bot.mp
    apply (LinearMap.ker_eq_bot').2
    intro B hB
    obtain ⟨D,hclosed,hδ,hb⟩ := hS B B.property
    apply Subtype.ext
    exact eq_zero_of_cube_zero J hL hclosed hδ hb fun m hm => by
      apply PiLp.ext
      intro j
      exact congrFun hB (⟨m,hm⟩,j)
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  have hcard : Fintype.card X = (2*J+1)^n * n^2 := by
    simp [X, pow_two]
  rw [Module.finrank_fintype_fun_eq_card, hcard] at hdim
  exact ⟨FiniteDimensional.of_injective restrict hinj, hdim⟩

/-- The magnetic span of physical energy pairs obeys the Fourier cube count.
The electric material is used only through its norm and lower quadratic bound. -/
theorem count_orthonormal_pairs {A : Electric n →L[ℂ] Electric n}
    {m Z : ℝ} (hm : 0 < m) (hA : ∀ E, m * ‖E‖^2 ≤ (inner ℂ E (A E)).re)
    (hsym : (A : Electric n →ₗ[ℂ] Electric n).IsSymmetric)
    (J : ℕ) (hJ : ‖A‖^2 / m * Z < (2 * Real.pi * J)^2)
    {ι : Type*} [Fintype ι] (B : ι → Magnetic n) (E : ι → Electric n)
    (z : ι → ℝ) (ho : Orthonormal ℂ B) (hz : ∀ i, 0 < z i) (hZ : ∀ i, z i ≤ Z)
    (hp : ∀ i, Pair 0 A (z i) (B i) (E i)) :
    Fintype.card ι ≤ (2*J+1)^n * n^2 := by
  classical
  let S := Submodule.span ℂ (Set.range B)
  have hmem (i : ι) : B i ∈ S := Submodule.subset_span ⟨i,rfl⟩
  have hL : 2 * (‖A‖^2 / m * Z / 2) < (2 * Real.pi * J)^2 := by linarith
  have hspan : ∀ u ∈ S, ∃ D, Closed 0 u ∧ Codifferential 0 u D ∧
      ‖D‖^2 ≤ (‖A‖^2 / m * Z / 2) * ‖u‖^2 := by
    intro u hu
    obtain ⟨b,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    let e := ∑ i, b i • E i
    let u := ∑ i, b i • B i
    let t (i : ι) := b i * (z i : ℂ)
    have hδ : Codifferential 0 u (A e) := by
      simpa only [u, e, map_sum, map_smul] using codifferential_sum b B _ fun i => (hp i).1
    have hd : Exterior 0 e (∑ i, t i • B i) := by
      simpa only [e, t, smul_smul] using exterior_sum b E _ fun i => (hp i).2
    have hpre (i : ι) : Exterior 0 ((z i : ℂ)⁻¹ • E i) (B i) := by
      intro m'
      have hz' : (z i : ℂ) ≠ 0 := by exact_mod_cast (hz i).ne'
      change exteriorMode (wave 0 m') ((z i : ℂ)⁻¹ • E i m') = B i m'
      rw [map_smul, (hp i).2 m']
      exact inv_smul_smul₀ hz' (B i m')
    have hclosed : Closed 0 u := exterior_closed (exterior_sum b _ B hpre)
    refine ⟨A e, hclosed, hδ, ?_⟩
    have hgreen := green (fun m' => (hclosed m').choose) hd hδ
    have hs := hsym e e
    change inner ℂ (A e) e = inner ℂ e (A e) at hs
    rw [hs, show inner ℂ u (∑ i, t i • B i) =
      ∑ i, conj (b i) * t i from ho.inner_sum b t Finset.univ] at hgreen
    have huSq : ‖u‖ ^ 2 = ∑ i, ‖b i‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      change (inner ℂ (∑ i, b i • B i) (∑ i, b i • B i)).re = _
      rw [ho.inner_sum b b Finset.univ, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]
    have hsum : (∑ i, conj (b i) * t i).re ≤ Z * ‖u‖ ^ 2 := by
      rw [huSq, Finset.mul_sum, Complex.re_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [show conj (b i) * t i = ((z i * Complex.normSq (b i) : ℝ) : ℂ) by
        simp only [t, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
        ring, Complex.ofReal_re, ← Complex.sq_norm]
      exact mul_le_mul_of_nonneg_right (hZ i) (sq_nonneg _)
    rw [hgreen, Complex.mul_re] at hsum
    norm_num at hsum
    have he : ‖e‖ ^ 2 ≤ Z * ‖u‖ ^ 2 / (2*m) := by
      apply (le_div_iff₀ (by positivity : 0 < 2*m)).2
      nlinarith [hA e]
    calc
      ‖A e‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖e‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm e) 2
      _ ≤ ‖A‖ ^ 2 * (Z * ‖u‖ ^ 2 / (2*m)) :=
        mul_le_mul_of_nonneg_left he (sq_nonneg _)
      _ = (‖A‖^2 / m * Z / 2) * ‖u‖^2 := by ring

  obtain ⟨hfin,hcard⟩ := finrank_le_cube J S hL hspan
  letI : FiniteDimensional ℂ S := hfin
  let U (i : ι) : S := ⟨B i,hmem i⟩
  have hU : Orthonormal ℂ U := ho
  exact hU.linearIndependent.fintype_card_le_finrank.trans hcard

/-- Positive Bloch frequencies are defined by actual nonzero magnetic modes. -/
def positiveFrequencies (k : Symbol.Wavevector n)
    (A : Electric n →L[ℂ] Electric n) (W : ℝ) : Set ℝ :=
  {ω | 0 < ω ∧ ω ≤ W ∧ ∃ B E, B ≠ 0 ∧ Pair k A (ω^2) B E}

theorem count_finite_subset {A : Electric n →L[ℂ] Electric n}
    {m W : ℝ} (hm : 0 < m)
    (hA : ∀ E, m * ‖E‖^2 ≤ (inner ℂ E (A E)).re)
    (hsym : (A : Electric n →ₗ[ℂ] Electric n).IsSymmetric)
    (J : ℕ) (hJ : ‖A‖^2 / m * W^2 < (2 * Real.pi * J)^2)
    {s : Set ℝ} (hfin : s.Finite) (hsub : s ⊆ positiveFrequencies 0 A W) :
    s.ncard ≤ (2*J+1)^n * n^2 := by
  classical
  letI : Fintype s := hfin.fintype
  choose B E hB hpair using fun i : s => (hsub i.property).2.2
  let f (i : s) : ℂ := (‖B i‖ : ℂ)⁻¹
  have ho : Orthonormal ℂ (fun i => f i • B i) := by
    constructor
    · intro i
      rw [norm_smul, show ‖f i‖ = ‖B i‖⁻¹ by simp [f]]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hB i))
    · intro i j hij
      have hne : (i : ℝ)^2 ≠ (j : ℝ)^2 := by
        intro heq
        apply hij
        apply Subtype.ext
        exact (sq_eq_sq₀ (hsub i.property).1.le (hsub j.property).1.le).1 heq
      rw [inner_smul_left, inner_smul_right, positive_pair_orthogonal hsym
        (sq_pos_of_pos (hsub i.property).1) (sq_pos_of_pos (hsub j.property).1)
        hne (hpair i) (hpair j)]
      simp
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  apply count_orthonormal_pairs hm hA hsym J hJ (fun i => f i • B i)
    (fun i => f i • E i) (fun i => (i : ℝ)^2) ho
    (fun i => sq_pos_of_pos (hsub i.property).1)
    (fun i => pow_le_pow_left₀ (hsub i.property).1.le (hsub i.property).2.1 2)
  intro i
  constructor <;> intro m'
  · change codifferentialMode (wave 0 m') (f i • B i m') = (A (f i • E i)) m'
    rw [map_smul, (hpair i).1 m', map_smul]
    rfl
  · change exteriorMode (wave 0 m') (f i • E i m') = (((i : ℝ)^2 : ℝ) : ℂ) • (f i • B i m')
    rw [map_smul, (hpair i).2 m']
    exact smul_comm (f i) (((i : ℝ)^2 : ℝ) : ℂ) (B i m')

/-- Actual periodic positive frequencies form a finite set. -/
theorem finite_positiveFrequencies {A : Electric n →L[ℂ] Electric n}
    {m W : ℝ} (hm : 0 < m)
    (hA : ∀ E, m * ‖E‖^2 ≤ (inner ℂ E (A E)).re)
    (hsym : (A : Electric n →ₗ[ℂ] Electric n).IsSymmetric)
    (J : ℕ) (hJ : ‖A‖^2 / m * W^2 < (2 * Real.pi * J)^2) :
    (positiveFrequencies 0 A W).Finite ∧
      (positiveFrequencies 0 A W).ncard ≤ (2*J+1)^n * n^2 := by
  have hf : (positiveFrequencies 0 A W).Finite := by
    by_contra hinf
    obtain ⟨s,hsub,hs,hsc⟩ := (show (positiveFrequencies 0 A W).Infinite from hinf)
      |>.exists_subset_ncard_eq ((2*J+1)^n * n^2 + 1)
    have h := count_finite_subset hm hA hsym J hJ hs hsub
    omega
  exact ⟨hf, count_finite_subset hm hA hsym J hJ hf (Set.Subset.rfl)⟩

/-- Uniform ellipticity and boundedness give a polynomial count for the
actual comparison fibers of a family of compressed media. -/
theorem polynomial_frequency_count
    (A : ℕ → Electric n →L[ℂ] Electric n)
    {m M b : ℝ} (hm : 0 < m)
    (hOp : ∀ N, ‖A N‖ ≤ M)
    (hA : ∀ N E, m * ‖E‖^2 ≤ (inner ℂ E (A N E)).re)
    (hsym : ∀ N, (A N : Electric n →ₗ[ℂ] Electric n).IsSymmetric) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ F : Finset ℝ, (↑F : Set ℝ) = positiveFrequencies 0 (A N) (b*N) ∧
        (F.card : ℝ) ≤ K * (N : ℝ)^n := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hpos : 0 ≤ M^2 / m * b^2 := by positivity
  obtain ⟨j,hj⟩ := exists_nat_gt (Real.sqrt (M^2 / m * b^2) / (2*Real.pi))
  have hj' : Real.sqrt (M^2 / m * b^2) < 2 * Real.pi * j := by
    simpa only [mul_comm _ (2 * Real.pi)] using (div_lt_iff₀ hπ).1 hj
  have hj'' : M^2 / m * b^2 < (2 * Real.pi * j)^2 := by
    simpa only [Real.sq_sqrt hpos] using pow_lt_pow_left₀ hj' (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
  refine ⟨((2*j+1)^n * n^2 : ℕ), by positivity, ?_⟩
  intro N hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hJ : ‖A N‖^2 / m * (b*N)^2 < (2 * Real.pi * (j*N : ℕ))^2 := by
    have hnorm : ‖A N‖^2 / m * b^2 ≤ M^2 / m * b^2 :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hOp N) 2) hm.le)
        (sq_nonneg b)
    push_cast
    calc
      ‖A N‖^2 / m * (b*N)^2 = (‖A N‖^2 / m * b^2) * (N : ℝ)^2 := by ring
      _ ≤ (M^2 / m * b^2) * (N : ℝ)^2 := mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)
      _ < (2 * Real.pi * j)^2 * (N : ℝ)^2 := mul_lt_mul_of_pos_right hj'' (by positivity)
      _ = _ := by ring
  obtain ⟨hf,hcount⟩ := finite_positiveFrequencies hm (hA N) (hsym N) (j*N) hJ
  refine ⟨hf.toFinset, hf.coe_toFinset, ?_⟩
  rw [← Set.ncard_eq_toFinset_card _ hf]
  have hcount' : ((positiveFrequencies 0 (A N) (b*N)).ncard : ℝ) ≤
      (2 * (j : ℝ) * N + 1)^n * (n : ℝ)^2 := by
    have hcast : ((positiveFrequencies 0 (A N) (b*N)).ncard : ℝ) ≤
        (((2*(j*N)+1)^n*n^2 : ℕ) : ℝ) := by exact_mod_cast hcount
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      mul_assoc] using hcast
  have hbase : 2 * (j : ℝ) * N + 1 ≤ (2 * j + 1) * N := by linarith
  push_cast
  calc
    _ ≤ (2 * (j : ℝ) * N + 1)^n * (n : ℝ)^2 := hcount'
    _ ≤ ((2 * (j : ℝ) + 1) * N)^n * (n : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase n) (sq_nonneg _)
    _ = _ := by rw [mul_pow]; ring




/-- The union of positive physical cell modes over a chosen momentum set. -/
def blochFrequencies (momenta : Set (Symbol.Wavevector n))
    (A : Electric n →L[ℂ] Electric n) : Set ℝ :=
  {ω | 0 < ω ∧ ∃ k ∈ momenta, ∃ B E, B ≠ 0 ∧ Pair k A (ω^2) B E}

/-- The periodic-frequency count discharges the count hypothesis of
dimension-parametric insertion. The remaining hypothesis is the collar
proximity estimate for the same physical Fourier fibers. -/
theorem gap_of_periodic_proximity {N₀ : ℕ} (hn : 0 < n)
    (A : ℕ → Electric n →L[ℂ] Electric n) (momenta : Set (Symbol.Wavevector n))
    {m M a b C : ℝ} (hm : 0 < m) (ha : 0 < a) (hab : a < b) (hC : 0 ≤ C)
    (hOp : ∀ N, ‖A N‖ ≤ M)
    (hA : ∀ N E, m * ‖E‖^2 ≤ (inner ℂ E (A N E)).re)
    (hsym : ∀ N, (A N : Electric n →ₗ[ℂ] Electric n).IsSymmetric)
    (hclose : ∀ N : ℕ, N₀ ≤ N → ∀ ω ∈ blochFrequencies momenta (A N),
      ω ∈ Set.Icc (a*N) (b*N) → ∃ ν ∈ positiveFrequencies 0 (A N) ((b+1)*N),
        |ω-ν| ≤ C * Real.sqrt N / (N : ℝ)^n) (F : ℝ) :
    ∃ (N : ℕ) (l r : ℝ), N₀ ≤ N ∧ F < l ∧ a*N < l ∧ l < r ∧ r < b*N ∧
      Disjoint (Set.Icc l r) (blochFrequencies momenta (A N)) := by
  classical
  obtain ⟨K,hK,hcount⟩ := polynomial_frequency_count (b := b+1) A hm hOp hA hsym
  choose P hP hcountP using hcount
  let points (N : ℕ) : Finset ℝ := if h : 1 ≤ N then P N h else ∅
  have hcnt (N : ℕ) (hN : max 1 N₀ ≤ N) :
      ((points N).card : ℝ) ≤ K * (N : ℝ)^n := by
    have h₁ : 1 ≤ N := (le_max_left _ _).trans hN
    simpa only [points, dif_pos h₁] using hcountP N h₁
  have hdist (N : ℕ) (hN : max 1 N₀ ≤ N) (ω : ℝ)
      (hω : ω ∈ blochFrequencies momenta (A N)) (hw : ω ∈ Set.Icc (a*N) (b*N)) :
      ∃ ν ∈ points N, |ω-ν| ≤ C * Real.sqrt N / (N : ℝ)^n := by
    obtain ⟨ν,hν,hbound⟩ := hclose N ((le_max_right _ _).trans hN) ω hω hw
    have h₁ : 1 ≤ N := (le_max_left _ _).trans hN
    refine ⟨ν, ?_, hbound⟩
    change ν ∈ (↑(points N) : Set ℝ)
    rwa [show points N = P N h₁ from dif_pos h₁, hP N h₁]
  obtain ⟨N,l,r,hN,hFl,hal,hlr,hrb,_,_,hdis⟩ :=
    MaxwellND.insertion_above_every_frequency hn ha hab hC hK points
      (fun N => blochFrequencies momenta (A N)) hcnt hdist F
  exact ⟨N,l,r,(le_max_right _ _).trans hN,hFl,hal,hlr,hrb,hdis⟩

section Fourier
open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 1000000

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

abbrev Torus (n : ℕ) := UnitAddTorus (Fin n)
abbrev TorusScalar (n : ℕ) := Lp ℂ 2 (volume : Measure (Torus n))
abbrev TorusField (n : ℕ) (ι : Type*) [Fintype ι] :=
  Lp (EuclideanSpace ℂ ι) 2 (volume : Measure (Torus n))

abbrev ScalarCoefficients (n : ℕ) := lp (fun _ : Lattice n => ℂ) 2
abbrev Coefficients (n : ℕ) (ι : Type*) [Fintype ι] :=
  lp (fun _ : Lattice n => EuclideanSpace ℂ ι) 2

def scalarFourier (n : ℕ) : ScalarCoefficients n ≃ₗᵢ[ℂ] TorusScalar n :=
  (UnitAddTorus.mFourierBasis (d := Fin n)).repr.symm

variable {ι : Type*} [Fintype ι]

private theorem summable_cell_mode (c : Coefficients n ι) :
    Summable fun n : Lattice n => ‖c n‖ ^ 2 := by
  simpa using (lp.hasSum_norm (p := 2) (by norm_num) c).summable

private def modeComponent (c : (Coefficients n ι)) (i : ι) : (ScalarCoefficients n) :=
  ⟨fun n => c n i, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2 <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (summable_cell_mode c).of_nonneg_of_le (fun _ => sq_nonneg _) fun n =>
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
        (by simpa using PiLp.norm_apply_le (c n) i)⟩

private def assembleModes (c : PiLp 2 (fun _ : ι => (ScalarCoefficients n))) : (Coefficients n ι) :=
  ⟨fun n => WithLp.toLp 2 (fun i => c i n),
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2 <| by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, PiLp.norm_sq_eq_of_L2]
      exact summable_sum fun i _ => by
        simpa using (lp.hasSum_norm (p := 2) (by norm_num) (c i)).summable⟩

private def modeComponents : (Coefficients n ι) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : ι => (ScalarCoefficients n)) where
  toFun c := WithLp.toLp 2 (modeComponent c)
  invFun := assembleModes
  left_inv c := by apply Subtype.ext; funext n; apply PiLp.ext; intro i; rfl
  right_inv c := by apply PiLp.ext; intro i; apply Subtype.ext; rfl
  map_add' c d := by apply PiLp.ext; intro i; apply Subtype.ext; rfl
  map_smul' a c := by apply PiLp.ext; intro i; apply Subtype.ext; rfl
  norm_map' c := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    have h (i : ι) : HasSum (fun n : Lattice n => ‖c n i‖ ^ 2) (‖modeComponent c i‖ ^ 2) := by
      simpa using lp.hasSum_norm (p := 2) (by norm_num) (modeComponent c i)
    have hs : HasSum (fun n : Lattice n => ∑ i : ι, ‖c n i‖ ^ 2)
         (∑ i : ι, ‖modeComponent c i‖ ^ 2) :=
      hasSum_sum fun i _ => h i
    simp_rw [← PiLp.norm_sq_eq_of_L2] at hs
    exact hs.unique (by simpa using lp.hasSum_norm (p := 2) (by norm_num) c)

theorem cellTorus_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : Lp E 2 (volume : Measure (Torus n))) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  have hi := L2.integrable_inner (𝕜 := ℂ) u u
  calc
    _ = (inner ℂ u u).re := (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
    _ = ∫ x, (inner ℂ (u x) (u x)).re := (integral_re hi).symm
    _ = _ := integral_congr_ae (.of_forall fun x => inner_self_eq_norm_sq (𝕜 := ℂ) (u x))

private def torusComponent (u : (TorusField n ι)) (i : ι) : (TorusScalar n) :=
  ((Lp.memLp u).eval_piLp i).toLp (fun x => u x i)

private def assembleTorus (u : PiLp 2 (fun _ : ι => (TorusScalar n))) : (TorusField n ι) :=
  (MemLp.of_eval_piLp fun i => Lp.memLp (u i)).toLp (fun x => WithLp.toLp 2 (fun i => u i x))

private theorem torusComponent_ae (u : (TorusField n ι)) (i : ι) :
    torusComponent u i =ᵐ[volume] fun x => u x i :=
  MemLp.coeFn_toLp _

private theorem assembleTorus_ae (u : PiLp 2 (fun _ : ι => (TorusScalar n))) :
    assembleTorus u =ᵐ[volume] fun x => WithLp.toLp 2 (fun i => u i x) :=
  MemLp.coeFn_toLp _

private def torusComponents : (TorusField n ι) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : ι => (TorusScalar n)) where
  toFun u := WithLp.toLp 2 (torusComponent u)
  invFun := assembleTorus
  left_inv u := by
    apply Lp.ext
    filter_upwards [assembleTorus_ae (WithLp.toLp 2 (torusComponent u)),
      ae_all_iff.mpr (torusComponent_ae u)] with x hx h
    exact hx.trans (PiLp.ext fun i => h i)
  right_inv u := by
    apply PiLp.ext
    intro i
    apply Lp.ext
    filter_upwards [torusComponent_ae (assembleTorus u) i, assembleTorus_ae u] with x hx h
    exact hx.trans (congrArg (fun v : (EuclideanSpace ℂ ι) => v i) h)
  map_add' u v := by
    apply PiLp.ext
    intro i
    apply Lp.ext
    filter_upwards [torusComponent_ae (u + v) i, torusComponent_ae u i, torusComponent_ae v i,
      Lp.coeFn_add u v, Lp.coeFn_add (torusComponent u i) (torusComponent v i)] with x h₀ h₁ h₂ h₃ h₄
    change torusComponent (u + v) i x = (torusComponent u i + torusComponent v i) x
    rw [h₀, h₃, h₄, Pi.add_apply, Pi.add_apply, PiLp.add_apply, h₁, h₂]
  map_smul' a u := by
    apply PiLp.ext
    intro i
    apply Lp.ext
    filter_upwards [torusComponent_ae (a • u) i, torusComponent_ae u i, Lp.coeFn_smul a u,
      Lp.coeFn_smul a (torusComponent u i)] with x h₀ h₁ h₂ h₃
    change torusComponent (a • u) i x = (a • torusComponent u i) x
    rw [h₀, h₂, h₃, Pi.smul_apply, Pi.smul_apply, PiLp.smul_apply, h₁]
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, cellTorus_norm_sq]
    change (∑ i, ‖torusComponent u i‖ ^ 2) = _
    simp_rw [cellTorus_norm_sq (torusComponent u _)]
    have h (i : ι) : Integrable (fun x => ‖torusComponent u i x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (torusComponent u i)).1).mp
        (Lp.memLp (torusComponent u i))
    rw [← integral_finset_sum _ (fun i _ => h i)]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (torusComponent_ae u)] with x hx
    simp [PiLp.norm_sq_eq_of_L2, hx]

/-- Vector Fourier synthesis on the unit torus with Haar probability measure. -/
def cellFourier (n : ℕ) (ι : Type*) [Fintype ι] : (Coefficients n ι) ≃ₗᵢ[ℂ] (TorusField n ι) :=
  modeComponents.trans <| (LinearIsometryEquiv.piLpCongrRight 2 fun _ : ι => (scalarFourier n)).trans
    torusComponents.symm


/-- Inverse Fourier synthesis agrees with the componentwise torus coefficients. -/
theorem cellFourier_symm_apply (u : TorusField n ι) (m : Lattice n) (j : ι) :
    (cellFourier n ι).symm u m j = UnitAddTorus.mFourierCoeff (fun x => u x j) m := by
  change (scalarFourier n).symm (torusComponent u j) m = _
  rw [show (scalarFourier n).symm = (UnitAddTorus.mFourierBasis (d := Fin n)).repr from rfl,
    UnitAddTorus.mFourierBasis_repr]
  apply integral_congr_ae
  filter_upwards [torusComponent_ae u j] with x hx
  simp [hx]


private theorem memLp_mul (a : Torus n → ℝ) (ha : AEMeasurable a volume) {M : ℝ}
    (hM : ∀ᵐ x ∂volume, |a x| ≤ M) (u : TorusField n ι) :
    MemLp (fun x => (a x : ℂ) • u x) 2 volume :=
  (Lp.memLp u).of_le_mul
    ((Complex.continuous_ofReal.measurable.comp_aemeasurable ha).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable u))
    (hM.mono fun x hx => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private def torusMulLinear (a : Torus n → ℝ) (ha : AEMeasurable a volume) {M : ℝ}
    (hM : ∀ᵐ x ∂volume, |a x| ≤ M) : TorusField n ι →ₗ[ℂ] TorusField n ι where
  toFun u := (memLp_mul a ha hM u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add u v, (memLp_mul a ha hM (u + v)).coeFn_toLp,
      (memLp_mul a ha hM u).coeFn_toLp, (memLp_mul a ha hM v).coeFn_toLp,
      Lp.coeFn_add ((memLp_mul a ha hM u).toLp _) ((memLp_mul a ha hM v).toLp _)]
      with x huv hsum hu hv hadd
    simp only [hsum, hadd, huv, Pi.add_apply, hu, hv, smul_add]
  map_smul' z u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul z u, (memLp_mul a ha hM (z • u)).coeFn_toLp,
      (memLp_mul a ha hM u).coeFn_toLp, Lp.coeFn_smul z ((memLp_mul a ha hM u).toLp _)]
      with x hzu hprod hu hsmul
    simp only [RingHom.id_apply, hprod, hsmul, hzu, Pi.smul_apply, hu]
    exact smul_comm _ _ _

private def torusMul (a : Torus n → ℝ) (ha : AEMeasurable a volume) {M : ℝ}
    (hM : ∀ᵐ x ∂volume, |a x| ≤ M) : TorusField n ι →L[ℂ] TorusField n ι :=
  (torusMulLinear a ha hM).mkContinuous M fun u => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(memLp_mul a ha hM u).coeFn_toLp, hM] with x hu hx
    change ‖(memLp_mul a ha hM u).toLp _ x‖ ≤ M * ‖u x‖
    rw [hu, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private theorem torusMul_ae (a : Torus n → ℝ) (ha : AEMeasurable a volume) {M : ℝ}
    (hM : ∀ᵐ x ∂volume, |a x| ≤ M) (u : TorusField n ι) :
    ∀ᵐ x ∂volume, torusMul a ha hM u x = (a x : ℂ) • u x :=
  (memLp_mul a ha hM u).coeFn_toLp

/-- Fourier conjugation of the actual bounded real scalar multiplier on the
unit-cell electric field. Measurable coefficients include sharp composites. -/
def scalarMaterial (a : Torus n → ℝ) (ha : AEMeasurable a volume) {M : ℝ}
    (hM : ∀ᵐ x ∂volume, |a x| ≤ M) : Electric n →L[ℂ] Electric n :=
  let F := cellFourier n (Fin n)
  F.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((torusMul a ha hM).comp F.toLinearIsometry.toContinuousLinearMap)

theorem scalarMaterial_ae (a : Torus n → ℝ) (ha : AEMeasurable a volume) {M : ℝ}
    (hM : ∀ᵐ x ∂volume, |a x| ≤ M) (u : Electric n) :
    ∀ᵐ x ∂volume, cellFourier n (Fin n) (scalarMaterial a ha hM u) x =
      (a x : ℂ) • cellFourier n (Fin n) u x := by
  let F := cellFourier n (Fin n)
  change ∀ᵐ x ∂volume, F (F.symm (torusMul a ha hM (F u))) x = (a x : ℂ) • F u x
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact torusMul_ae a ha hM (F u)

theorem norm_scalarMaterial_le (a : Torus n → ℝ) (ha : AEMeasurable a volume) {M : ℝ}
    (hM : ∀ᵐ x ∂volume, |a x| ≤ M) (hM₀ : 0 ≤ M) :
    ‖scalarMaterial a ha hM‖ ≤ M := by
  apply (scalarMaterial a ha hM).opNorm_le_bound hM₀
  intro u
  rw [← (cellFourier n (Fin n)).norm_map (scalarMaterial a ha hM u),
    ← (cellFourier n (Fin n)).norm_map u]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [scalarMaterial_ae a ha hM u, hM] with x hu hx
  rw [hu, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem scalarMaterial_symmetric (a : Torus n → ℝ) (ha : AEMeasurable a volume) {M : ℝ}
    (hM : ∀ᵐ x ∂volume, |a x| ≤ M) :
    (scalarMaterial a ha hM : Electric n →ₗ[ℂ] Electric n).IsSymmetric := by
  intro u v
  change inner ℂ (scalarMaterial a ha hM u) v = inner ℂ u (scalarMaterial a ha hM v)
  let F := cellFourier n (Fin n)
  rw [← F.inner_map_map (scalarMaterial a ha hM u) v,
    ← F.inner_map_map u (scalarMaterial a ha hM v), L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [scalarMaterial_ae a ha hM u, scalarMaterial_ae a ha hM v] with x hu hv
  change inner ℂ (F (scalarMaterial a ha hM u) x) (F v x) =
    inner ℂ (F u x) (F (scalarMaterial a ha hM v) x)
  rw [hu, hv, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem scalarMaterial_coercive (a : Torus n → ℝ) (ha : AEMeasurable a volume) {m M : ℝ}
    (hM : ∀ᵐ x ∂volume, |a x| ≤ M) (hm : ∀ᵐ x ∂volume, m ≤ a x) (u : Electric n) :
    m * ‖u‖^2 ≤ (inner ℂ u (scalarMaterial a ha hM u)).re := by
  let F := cellFourier n (Fin n)
  rw [← F.norm_map u, ← F.inner_map_map u (scalarMaterial a ha hM u),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, L2.inner_def]
  change m * RCLike.re (∫ x, inner ℂ (F u x) (F u x)) ≤
    RCLike.re (∫ x, inner ℂ (F u x) (F (scalarMaterial a ha hM u) x))
  have h₀ := L2.integrable_inner (𝕜 := ℂ) (F u) (F u)
  have h₁ := L2.integrable_inner (𝕜 := ℂ) (F u) (F (scalarMaterial a ha hM u))
  rw [← integral_re h₀, ← integral_re h₁, ← integral_const_mul]
  apply integral_mono_ae (h₀.re.const_mul _) h₁.re
  filter_upwards [scalarMaterial_ae a ha hM u, hm] with x hu hx
  change m * (inner ℂ (F u x) (F u x)).re ≤
    (inner ℂ (F u x) (F (scalarMaterial a ha hM u) x)).re
  rw [hu, inner_smul_right, inner_self_eq_norm_sq_to_K]
  change m * (((‖F u x‖ : ℝ) : ℂ)^2).re ≤
    ((a x : ℂ) * (((‖F u x‖ : ℝ) : ℂ)^2)).re
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

end Fourier
end MaxwellND.Cell
