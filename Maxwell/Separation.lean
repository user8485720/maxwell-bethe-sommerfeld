import Mathlib

/-!
# The differential identities behind Maxwell separation

The ambient commutative real algebra can contain complex fields. Constants act through
the algebra map. Three commuting ordinary derivatives act on a common algebra containing
the fields, dielectric coefficients and products. The concrete smooth-function instance
is given below. Vector components and the two curls are explicit.
-/

namespace Maxwell.Separation

abbrev Axis := Fin 3
abbrev Vector (A : Type*) := Axis → A

structure PartialDerivatives (A : Type*) [CommRing A] [Algebra ℝ A] where
  partialD : Axis → Derivation ℝ A A
  commute : ∀ i j f, partialD i (partialD j f) = partialD j (partialD i f)

section Differential

variable {A : Type*} [CommRing A] [Algebra ℝ A]
variable (P : PartialDerivatives A)

abbrev c (r : ℝ) : A := algebraMap ℝ A r

def grad (f : A) : Vector A := fun i => P.partialD i f
def div (F : Vector A) : A := ∑ i, P.partialD i (F i)
def lap (f : A) : A := ∑ i, P.partialD i (P.partialD i f)

def curl (F : Vector A) : Vector A :=
  ![P.partialD 1 (F 2) - P.partialD 2 (F 1),
    P.partialD 2 (F 0) - P.partialD 0 (F 2),
    P.partialD 0 (F 1) - P.partialD 1 (F 0)]

def curlCurl (F : Vector A) : Vector A := curl P (curl P F)

theorem curl_grad (f : A) : curl P (grad P f) = 0 := by
  funext i
  fin_cases i <;> simp [curl, grad, P.commute]

theorem div_curl (F : Vector A) : div P (curl P F) = 0 := by
  simp [div, curl, Fin.sum_univ_three, P.commute]

theorem curlCurl_components (F : Vector A) (i : Axis) :
    curlCurl P F i = P.partialD i (div P F) - lap P (F i) := by
  fin_cases i <;> simp [curlCurl, curl, div, lap, Fin.sum_univ_three, P.commute 1 0, P.commute 2 1, P.commute 2 0] <;> abel

theorem curlCurl_add (F G : Vector A) :
    curlCurl P (F + G) = curlCurl P F + curlCurl P G := by
  funext i
  simp only [curlCurl_components, div, lap, Pi.add_apply, map_add, Finset.sum_add_distrib]
  abel

theorem curlCurl_grad (f : A) : curlCurl P (grad P f) = 0 := by
  rw [curlCurl, curl_grad]
  funext i
  fin_cases i <;> simp [curl]

/-- A constant diagonal matrix such as the manuscript's diag(-1,0,1). -/
def diag (l : Vector ℝ) (F : Vector A) : Vector A := fun i => c (l i) * F i

def potentialSum (V : Vector A) : A := ∑ i, V i
def base (E : ℝ) (l : Vector ℝ) (V : Vector A) : A := c E - ∑ i, c (l i) * V i
def dielectric (B C : A) (l : Vector ℝ) (i : Axis) : A := B + c (l i) * C
def mulD (B C : A) (l : Vector ℝ) (F : Vector A) : Vector A :=
  fun i => dielectric B C l i * F i

/-- Potentials vary only in their corresponding coordinate. -/
def Axial (V : Vector A) : Prop := ∀ i j, i ≠ j → P.partialD i (V j) = 0

theorem axial_derivative (l : Vector ℝ) (E : ℝ) (V : Vector A) (hV : Axial P V) (i : Axis) :
    P.partialD i (base E l V) + c (l i) * P.partialD i (potentialSum V) = 0 := by
  have hsum : (∑ j, P.partialD i (V j)) = P.partialD i (V i) :=
    Finset.sum_eq_single i (fun j _ hj => hV i j (Ne.symm hj)) (by simp)
  have hweighted : (∑ j, c (l j) * P.partialD i (V j)) = c (l i) * P.partialD i (V i) :=
    Finset.sum_eq_single i (fun j _ hj => by rw [hV i j (Ne.symm hj), mul_zero]) (by simp)
  simp [base, potentialSum, Derivation.leibniz, smul_eq_mul, hsum, hweighted]

/-- The Maxwell equation forces the weighted divergence to vanish. -/
theorem div_dielectric_zero {B C : A} {l : Vector ℝ} {F : Vector A}
    (hF : curlCurl P F = mulD B C l F) : div P (mulD B C l F) = 0 := by
  rw [← hF]
  exact div_curl P _

theorem weighted_divergence (B C : A) (l : Vector ℝ) (F : Vector A)
    (hax : ∀ i, P.partialD i B + c (l i) * P.partialD i C = 0) :
    div P (mulD B C l F) = B * div P F + C * div P (diag l F) := by
  have hder : ∀ i, P.partialD i (dielectric B C l i) = 0 := by
    intro i
    simpa [dielectric, smul_eq_mul] using hax i
  simp only [div, mulD, Derivation.leibniz, smul_eq_mul, hder, mul_zero, add_zero,
    diag, Derivation.map_algebraMap, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [dielectric]
  ring

/-- The two divergences determine the smooth scalar f whenever B is invertible. -/
theorem exists_divergence_potential {B C : A} {l : Vector ℝ} {F : Vector A}
    (hB : IsUnit B) (hax : ∀ i, P.partialD i B + c (l i) * P.partialD i C = 0)
    (hF : curlCurl P F = mulD B C l F) :
    ∃ f : A, div P F = -(C*f) ∧ div P (diag l F) = B*f := by
  obtain ⟨u, rfl⟩ := hB
  have hw := div_dielectric_zero P hF
  rw [weighted_divergence P _ _ _ _ hax] at hw
  refine ⟨(↑u⁻¹ : A) * div P (diag l F), ?_, ?_⟩
  · have h := congrArg (fun x : A => (↑u⁻¹ : A) * x) hw
    simp only [mul_add, ← mul_assoc, Units.inv_mul, one_mul, mul_zero] at h
    linear_combination h
  · simp [← mul_assoc]

theorem curlCurl_commutator (l : Vector ℝ) (F : Vector A) (i : Axis) :
    curlCurl P (diag l F) i - c (l i) * curlCurl P F i =
      P.partialD i (div P (diag l F)) - c (l i) * P.partialD i (div P F) := by
  rw [curlCurl_components, curlCurl_components]
  simp only [lap, diag, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul,
    mul_zero, add_zero, ← Finset.mul_sum]
  ring

/-- T F = L F + grad f is again an electric Maxwell solution. -/
theorem hidden_symmetry {B C f : A} {l : Vector ℝ} {F : Vector A}
    (hax : ∀ i, P.partialD i B + c (l i) * P.partialD i C = 0)
    (hF : curlCurl P F = mulD B C l F)
    (hdiv : div P F = -(C*f)) (hdivL : div P (diag l F) = B*f) :
    curlCurl P (diag l F + grad P f) = mulD B C l (diag l F + grad P f) := by
  rw [curlCurl_add, curlCurl_grad, add_zero]
  funext i
  have hc := curlCurl_commutator P l F i
  rw [hF, hdivL, hdiv] at hc
  simp only [map_neg, Derivation.leibniz, smul_eq_mul, mulD, dielectric] at hc
  simp only [mulD, dielectric, Pi.add_apply, diag, grad]
  linear_combination hc + f * hax i

/-- Components of the hidden-symmetry eigenvector equation. -/
def EigenComponents (l : Vector ℝ) (t : ℝ) (F : Vector A) (f : A) : Prop :=
  ∀ i, c (t - l i) * F i = P.partialD i f

theorem eigen_components {l : Vector ℝ} {t : ℝ} {F : Vector A} {f : A}
    (h : diag l F + grad P f = t • F) : EigenComponents P l t F f := by
  intro i
  have h' := congrFun h i
  simp only [Pi.add_apply, diag, grad, Pi.smul_apply, Algebra.smul_def] at h'
  simp only [c, map_sub]
  linear_combination -h'

def axialOperator (V : Vector A) (l : Vector ℝ) (t : ℝ) (i : Axis) (g : A) : A :=
  -(P.partialD i (P.partialD i g)) - c (t - l i) * V i * g

theorem axial_on_eigenvector {l : Vector ℝ} {t : ℝ} {F : Vector A} {f : A}
    (V : Vector A) (h : EigenComponents P l t F f) (i : Axis) :
    axialOperator P V l t i f = -c (t-l i) * (P.partialD i (F i) + V i * f) := by
  have hd := congrArg (P.partialD i) (h i)
  simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_algebraMap, mul_zero, add_zero] at hd
  rw [axialOperator, ← hd]
  ring

/-- Sum of the scalar Schrödinger operators, valid also at a pole. -/
theorem scalar_energy_equation {l : Vector ℝ} {E t : ℝ} {V F : Vector A} {f : A}
    (h : EigenComponents P l t F f)
    (hdiv : div P F = -(potentialSum V * f)) (hdivL : div P (diag l F) = base E l V * f) :
    (∑ i, axialOperator P V l t i f) = c E * f := by
  simp only [axial_on_eigenvector P V h, Fin.sum_univ_three, div, potentialSum, base, diag,
    Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero, add_zero, c,
    map_sub] at hdiv hdivL ⊢
  linear_combination -c t * hdiv + hdivL

private theorem inverse_constant {d : ℝ} (hd : d ≠ 0) (x : A) :
    c d⁻¹ * (c d * x) = x := by
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]

/-- Outside the three poles an eigenfield yields a nonzero scalar solving both equations. -/
theorem regular_scalar_equations {l : Vector ℝ} {E t : ℝ} {V F : Vector A} {f : A}
    (hreg : ∀ i, t ≠ l i) (hF : F ≠ 0) (h : EigenComponents P l t F f)
    (hdiv : div P F = -(potentialSum V * f)) (hdivL : div P (diag l F) = base E l V * f) :
    f ≠ 0 ∧ (∑ i, axialOperator P V l t i f) = c E * f ∧
      (∑ i, c (t-l i)⁻¹ * axialOperator P V l t i f) = 0 := by
  refine ⟨?_, scalar_energy_equation P h hdiv hdivL, ?_⟩
  · intro hf
    apply hF
    funext i
    rw [← inverse_constant (sub_ne_zero.mpr (hreg i)) (F i), h i, hf, map_zero, mul_zero]
    rfl
  · have hterm (i : Axis) :
        c (t-l i)⁻¹ * axialOperator P V l t i f = -(P.partialD i (F i) + V i * f) := by
      rw [axial_on_eigenvector P V h, neg_mul, mul_neg, inverse_constant (sub_ne_zero.mpr (hreg i))]
    simp only [hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    change -(div P F + potentialSum V * f) = 0
    rw [hdiv, neg_add_cancel, neg_zero]

omit [Algebra ℝ A] in
private theorem erase_axis (a : Axis → A) (m : Axis) (hm : a m = 0) :
    (∑ i ∈ Finset.univ.erase m, a i) = ∑ i, a i := by
  have hh := Finset.sum_erase_add (s := Finset.univ) a (Finset.mem_univ m)
  simpa only [hm, add_zero] using hh

/-- At t=l_m, either f or the longitudinal field component is a nonzero solution of the
two transverse scalar operators. The second branch includes modes for which f vanishes. -/
theorem pole_scalar_equation_with_witness {l : Vector ℝ} {E : ℝ} {V F : Vector A} {f : A}
    (m : Axis) (hl : Function.Injective l) (hF : F ≠ 0)
    (hMax : curlCurl P F = mulD (base E l V) (potentialSum V) l F)
    (h : EigenComponents P l (l m) F f)
    (hdiv : div P F = -(potentialSum V * f)) (hdivL : div P (diag l F) = base E l V * f) :
    ∃ g : A, (g = f ∨ g = F m) ∧ g ≠ 0 ∧ P.partialD m g = 0 ∧
      (∑ i ∈ Finset.univ.erase m, axialOperator P V l (l m) i g) = c E * g := by
  have hm (g : A) (hg : P.partialD m g = 0) : axialOperator P V l (l m) m g = 0 := by
    simp [axialOperator, hg]
  by_cases hf : f = 0
  · subst f
    have hout (j : Axis) (hj : j ≠ m) : F j = 0 := by
      rw [← inverse_constant (sub_ne_zero.mpr (hl.ne (Ne.symm hj))) (F j), h j, map_zero, mul_zero]
    have hdiv0 : div P F = 0 := by simpa only [mul_zero, neg_zero] using hdiv
    have hdm : P.partialD m (F m) = 0 := by
      rw [div, Finset.sum_eq_single m] at hdiv0
      · exact hdiv0
      · intro j _ hj
        rw [hout j hj, map_zero]
      · simp
    refine ⟨F m, Or.inr rfl, ?_, hdm, ?_⟩
    · intro hzero
      apply hF
      funext j
      by_cases hj : j = m
      · simpa [hj] using hzero
      · exact hout j hj
    · rw [erase_axis _ m (hm _ hdm)]
      have he := congrFun hMax m
      rw [curlCurl_components, hdiv0, map_zero, zero_sub] at he
      simp only [axialOperator, lap, mulD, dielectric, base, potentialSum, Fin.sum_univ_three,
        c, map_sub] at he ⊢
      linear_combination he
  · have hdm : P.partialD m f = 0 := by simpa using (h m).symm
    refine ⟨f, Or.inl rfl, hf, hdm, ?_⟩
    rw [erase_axis _ m (hm _ hdm)]
    exact scalar_energy_equation P h hdiv hdivL

theorem pole_scalar_equation {l : Vector ℝ} {E : ℝ} {V F : Vector A} {f : A}
    (m : Axis) (hl : Function.Injective l) (hF : F ≠ 0)
    (hMax : curlCurl P F = mulD (base E l V) (potentialSum V) l F)
    (h : EigenComponents P l (l m) F f)
    (hdiv : div P F = -(potentialSum V * f)) (hdivL : div P (diag l F) = base E l V * f) :
    ∃ g : A, g ≠ 0 ∧ P.partialD m g = 0 ∧
      (∑ i ∈ Finset.univ.erase m, axialOperator P V l (l m) i g) = c E * g := by
  obtain ⟨g, _, h₁, h₂, h₃⟩ := pole_scalar_equation_with_witness P m hl hF hMax h hdiv hdivL
  exact ⟨g, h₁, h₂, h₃⟩

/-- Joint coefficient data. The completeness and diagonalization assertions below are
interfaces for the one-dimensional Floquet expansion on a fixed Bloch domain U. -/
structure ProductModes (V : Vector A) (l : Vector ℝ) (t : ℝ)
    (U : Submodule ℝ A) (J : Type*) where
  coeff : J → A →ₗ[ℝ] ℂ
  levels : J → Vector ℝ
  detects : ∀ f ∈ U, f ≠ 0 → ∃ j, coeff j f ≠ 0
  diagonal : ∀ f ∈ U, ∀ j i,
    coeff j (axialOperator P V l t i f) = (levels j i : ℂ) * coeff j f

private theorem coeff_constant (q : A →ₗ[ℝ] ℂ) (r : ℝ) (f : A) :
    q (c r * f) = (r : ℂ) * q f := by
  rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
  rfl

theorem regular_levels {V : Vector A} {l : Vector ℝ} {E t : ℝ}
    {U : Submodule ℝ A} {J : Type*} (modes : ProductModes P V l t U J)
    {f : A} (hf : f ∈ U) (hne : f ≠ 0)
    (h₁ : (∑ i, axialOperator P V l t i f) = c E * f)
    (h₂ : (∑ i, c (t-l i)⁻¹ * axialOperator P V l t i f) = 0) :
    ∃ j, (∑ i, modes.levels j i) = E ∧ (∑ i, modes.levels j i / (t-l i)) = 0 := by
  obtain ⟨j, hj⟩ := modes.detects f hf hne
  refine ⟨j, ?_, ?_⟩
  · have h' := congrArg (modes.coeff j) h₁
    simp only [map_sum, modes.diagonal _ hf, coeff_constant, ← Finset.sum_mul] at h'
    have := mul_right_cancel₀ hj h'
    exact_mod_cast this
  · have h' := congrArg (modes.coeff j) h₂
    simp only [map_sum, coeff_constant, modes.diagonal _ hf, ← mul_assoc, ← Finset.sum_mul,
      map_zero, mul_eq_zero, hj, or_false] at h'
    simp only [div_eq_inv_mul]
    exact_mod_cast h'

theorem pole_levels {V : Vector A} {l : Vector ℝ} {E : ℝ} (m : Axis)
    {U : Submodule ℝ A} {J : Type*} (modes : ProductModes P V l (l m) U J)
    {g : A} (hg : g ∈ U) (hne : g ≠ 0)
    (hE : (∑ i ∈ Finset.univ.erase m, axialOperator P V l (l m) i g) = c E * g) :
    ∃ j, (∑ i ∈ Finset.univ.erase m, modes.levels j i) = E := by
  obtain ⟨j, hj⟩ := modes.detects g hg hne
  have h' := congrArg (modes.coeff j) hE
  simp only [map_sum, modes.diagonal _ hg, coeff_constant, ← Finset.sum_mul] at h'
  have := mul_right_cancel₀ hj h'
  exact ⟨j, by exact_mod_cast this⟩

end Differential

/-- The three diagonal entries used in the manuscript. -/
def principalAxes : Vector ℝ := ![-1,0,1]

theorem principalAxes_injective : Function.Injective principalAxes := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [principalAxes] at h

theorem material_bounds (E : ℝ) (V : Vector ℝ) (hV : ∀ i, |V i| ≤ 1/32) :
    E-2/32 ≤ base E principalAxes V ∧
    ∀ i, E-3/32 ≤ dielectric (base E principalAxes V) (potentialSum V) principalAxes i ∧
         dielectric (base E principalAxes V) (potentialSum V) principalAxes i ≤ E+3/32 := by
  have ha2 : (![-1,0,1] : Vector ℝ) 2 = 1 := rfl
  have h0 := abs_le.mp (hV 0)
  have h1 := abs_le.mp (hV 1)
  have h2 := abs_le.mp (hV 2)
  constructor
  · simp [base, Fin.sum_univ_three, principalAxes, c]
    linarith
  · intro i
    fin_cases i <;> norm_num [dielectric, base, potentialSum, Fin.sum_univ_three, principalAxes, ha2, c] <;> constructor <;> linarith

/-- Ellipticity of the augmented Maxwell symbol. The double sum counts each
component of the cross product twice, hence the factor 1/2. -/
theorem principal_symbol_pos (b ξ : Vector ℝ) (u : Vector ℂ) (hb : ∀ i, 0 < b i)
    (hξ : ξ ≠ 0) (hu : u ≠ 0) :
    0 < (∑ i, ∑ j, ‖(ξ i : ℂ)*u j - (ξ j : ℂ)*u i‖^2)/2 +
        ‖∑ i, ((b i * ξ i : ℝ) : ℂ) * u i‖^2 := by
  by_contra! h
  have hnn (i : Axis) : 0 ≤ ∑ j, ‖(ξ i : ℂ)*u j - (ξ j : ℂ)*u i‖^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hn : 0 ≤ ∑ i, ∑ j, ‖(ξ i : ℂ)*u j - (ξ j : ℂ)*u i‖^2 :=
    Finset.sum_nonneg (fun i _ => hnn i)
  have hdot : (∑ i, ((b i * ξ i : ℝ) : ℂ) * u i) = 0 := by
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖∑ i, ((b i * ξ i : ℝ) : ℂ) * u i‖]
  have hc (i j : Axis) : (ξ i : ℂ)*u j - (ξ j : ℂ)*u i = 0 := by
    have h1 := Finset.single_le_sum (s := Finset.univ) (fun k _ => hnn k) (Finset.mem_univ i)
    have h2 := Finset.single_le_sum (s := Finset.univ)
      (fun k _ => sq_nonneg ‖(ξ i : ℂ)*u k - (ξ k : ℂ)*u i‖) (Finset.mem_univ j)
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖∑ i, ((b i * ξ i : ℝ) : ℂ) * u i‖]
  obtain ⟨k, hk⟩ : ∃ k, ξ k ≠ 0 := by simpa [funext_iff] using hξ
  have hbξ : 0 < ∑ j, b j * (ξ j)^2 := by
    apply Finset.sum_pos'
    · exact fun j _ => mul_nonneg (hb j).le (sq_nonneg _)
    · exact ⟨k, Finset.mem_univ _, mul_pos (hb k) (sq_pos_of_ne_zero hk)⟩
  apply hu
  funext i
  change u i = 0
  have hsum : (∑ j, b j * (ξ j)^2 : ℝ) ≠ (0:ℂ) := by
    exact_mod_cast hbξ.ne'
  have hsum' : ((∑ j, b j * (ξ j)^2 : ℝ) : ℂ) * u i = 0 := by
    push_cast
    rw [Finset.sum_mul]
    calc
      _ = ∑ j, (ξ i : ℂ) * (((b j : ℂ) * (ξ j : ℂ)) * u j) := by
        apply Finset.sum_congr rfl
        intro j _
        linear_combination -((b j : ℂ) * (ξ j : ℂ)) * hc i j
      _ = _ := by
        push_cast at hdot
        rw [← Finset.mul_sum, hdot, mul_zero]
  exact (mul_eq_zero.mp hsum').resolve_left hsum

open scoped InnerProductSpace

/-- On a nonzero finite-dimensional Bloch solution space, compression of the real diagonal
L has an eigenvalue in [-1,1]. Q_i are the three component integrals of the D-inner product.
This lemma leaves the construction and finite dimension of the weak solution space explicit. -/
theorem compression_eigenpair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Nontrivial H] (S : H →ₗ[ℝ] H)
    (l : Vector ℝ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1)
    (Q : Axis → H → H → ℝ) (hsym : ∀ i f g, Q i f g = Q i g f)
    (hpos : ∀ i f, 0 ≤ Q i f f)
    (hid : ∀ f g, ⟪f,g⟫_ℝ = ∑ i, Q i f g)
    (hS : ∀ f g, ⟪S f,g⟫_ℝ = ∑ i, l i * Q i f g) :
    ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ ∃ F : H, F ≠ 0 ∧ S F = t • F := by
  have hself : S.IsSymmetric := by
    intro f g
    rw [real_inner_comm (S g) f, hS, hS]
    exact Finset.sum_congr rfl (fun i _ => by rw [hsym i f g])
  let j : Fin (Module.finrank ℝ H) := ⟨0, Module.finrank_pos⟩
  let t := hself.eigenvalues rfl j
  let F := hself.eigenvectorBasis rfl j
  have heig : S F = t • F := hself.apply_eigenvectorBasis rfl j
  have hne : F ≠ 0 := (hself.hasEigenvector_eigenvectorBasis rfl j).2
  have hnorm : 0 < ⟪F,F⟫_ℝ := real_inner_self_pos.mpr hne
  have he := hS F F
  rw [heig, real_inner_smul_left] at he
  have hlower : -(∑ i, Q i F F) ≤ ∑ i, l i * Q i F F := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [mul_nonneg (show 0 ≤ l i + 1 by linarith [(hl i).1]) (hpos i F)]
  have hupper : (∑ i, l i * Q i F F) ≤ ∑ i, Q i F F := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [mul_nonneg (sub_nonneg.mpr (hl i).2) (hpos i F)]
  rw [← hid F F, ← he] at hlower hupper
  exact ⟨t, by nlinarith, by nlinarith, F, hne, heig⟩


namespace Smooth
noncomputable section
open scoped ContDiff

abbrev X := Axis → ℝ
def functions : Subalgebra ℝ (X → ℂ) where
  carrier := {u | ContDiff ℝ ∞ u}
  mul_mem' {f g} hf hg := (show ContDiff ℝ ∞ f from hf).mul (show ContDiff ℝ ∞ g from hg)
  add_mem' {f g} hf hg := (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  algebraMap_mem' r := by
    change ContDiff ℝ ∞ (fun _ : X => (r : ℂ))
    exact contDiff_const

abbrev A := ↥functions
def dir (i : Axis) : X := Pi.single i 1

theorem smooth (u : A) : ContDiff ℝ ∞ (u : X → ℂ) := u.property

def partialF (i : Axis) (u : A) : A :=
  ⟨fun x => (fderiv ℝ (u : X → ℂ) x) (dir i),
   ((smooth u).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩

theorem differentiable (u : A) (x : X) : DifferentiableAt ℝ (u : X → ℂ) x :=
  ((smooth u).differentiable (by simp)) x

def partialDer (i : Axis) : Derivation ℝ A A where
  toFun := partialF i
  map_add' u v := by
    apply Subtype.ext
    funext x
    change fderiv ℝ ((u : X → ℂ) + v.val) x (dir i) = _
    rw [fderiv_add (differentiable u x) (differentiable v x)]
    rfl
  map_smul' r u := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (r • (u : X → ℂ)) x (dir i) = _
    rw [fderiv_const_smul (differentiable u x)]
    rfl
  map_one_eq_zero' := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (fun _ : X => (1 : ℂ)) x (dir i) = 0
    simp
  leibniz' u v := by
    apply Subtype.ext
    funext x
    change fderiv ℝ ((u : X → ℂ) * v.val) x (dir i) =
      u.val x * (fderiv ℝ v.val x) (dir i) + v.val x * (fderiv ℝ u.val x) (dir i)
    rw [fderiv_mul (differentiable u x) (differentiable v x)]
    rfl

theorem eval_second (f : A) (x : X) (i j : Axis) :
    fderiv ℝ (fun y => fderiv ℝ f.val y (dir j)) x (dir i) =
    fderiv ℝ (fderiv ℝ f.val) x (dir i) (dir j) := by
  have hh := ((smooth f).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  rw [fderiv_clm_apply (hh x) (differentiableAt_const (dir j))]
  simp

theorem mixed (i j : Axis) (f : A) : partialDer i (partialDer j f) = partialDer j (partialDer i f) := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (fun y => fderiv ℝ f.val y (dir j)) x (dir i) =
    fderiv ℝ (fun y => fderiv ℝ f.val y (dir i)) x (dir j)
  rw [eval_second, eval_second]
  exact ((smooth f).contDiffAt.isSymmSndFDerivAt (by simpa using (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))) _ _
/-- The abstract calculus realized by ordinary coordinate derivatives on smooth complex fields. -/
def calculus : PartialDerivatives A where
  partialD := partialDer
  commute := mixed

theorem unit_of_nonzero (u : A) (hu : ∀ x, u.val x ≠ 0) : IsUnit u := by
  let v : A := ⟨fun x => (u.val x)⁻¹, (smooth u).inv hu⟩
  apply isUnit_iff_exists_inv.mpr
  refine ⟨v, ?_⟩
  apply Subtype.ext
  funext x
  exact mul_inv_cancel₀ (hu x)

/-- Pull back a one-dimensional profile along its coordinate projection. -/
def liftAxis (j : Axis) (v : ℝ → ℂ) (hv : ContDiff ℝ ∞ v) : A :=
  ⟨fun x => v (x j), hv.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Axis => ℝ) j).contDiff⟩

theorem liftAxis_offDiagonal (i j : Axis) (hij : i ≠ j) (v : ℝ → ℂ) (hv : ContDiff ℝ ∞ v) :
    partialDer i (liftAxis j v hv) = 0 := by
  apply Subtype.ext
  funext x
  let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Axis => ℝ) j
  change fderiv ℝ (v ∘ (π : X → ℝ)) x (dir i) = 0
  rw [fderiv_comp x ((hv.differentiable (by simp)) _) (π.differentiableAt), π.fderiv]
  simp [π, dir, Pi.single_eq_of_ne (Ne.symm hij)]
open MeasureTheory

def conjugate (f : A) : A :=
  ⟨fun x => star (f.val x), Complex.conjCLE.contDiff.comp (smooth f)⟩

theorem partial_conjugate (i : Axis) (f : A) :
    partialDer i (conjugate f) = conjugate (partialDer i f) := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (Complex.conjCLE ∘ f.val) x (dir i) = star (fderiv ℝ f.val x (dir i))
  rw [fderiv_comp x Complex.conjCLE.differentiableAt (differentiable f x), Complex.conjCLE.fderiv]
  rfl

/-- Opposite face traces on the closed Bloch cell. -/
def FaceMultiplier (T : ℝ) (ρ : Vector ℂ) (f : A) : Prop :=
  ∀ (i : Axis) (y : Fin 2 → ℝ),
    f.val (i.insertNth T y) = ρ i * f.val (i.insertNth 0 y)

theorem integral_div_zero (T : ℝ) (hT : 0 ≤ T) (W : Vector A)
    (hface : ∀ (i : Axis) (y : Fin 2 → ℝ),
      (W i).val (i.insertNth T y) = (W i).val (i.insertNth 0 y)) :
    (∫ x in Set.Icc (0 : X) (fun _ => T), (div calculus W).val x) = 0 := by
  have hcont : Continuous (fun x : X => ∑ i : Axis, (fderiv ℝ (W i).val x) (dir i)) := by
    apply continuous_finset_sum
    intro i _
    exact (smooth (partialF i (W i))).continuous
  have h := integral_divergence_of_hasFDerivAt_off_countable' (0 : X) (fun _ => T)
    (fun _ => hT) (fun i => (W i).val) (fun i => fderiv ℝ (W i).val) ∅ Set.countable_empty
    (fun i => (smooth (W i)).continuous.continuousOn)
    (fun x _ i => (differentiable (W i) x).hasFDerivAt)
    (hcont.continuousOn.integrableOn_compact isCompact_Icc)
  change (∫ x in Set.Icc (0 : X) (fun _ => T), ∑ i : Axis, (fderiv ℝ (W i).val x) (dir i)) = 0
  exact h.trans (by simp [hface])

/-- The boundary contribution to the Green identity cancels for a common unitary Bloch phase. -/
theorem gradient_orthogonal (T : ℝ) (hT : 0 ≤ T) {ρ : Vector ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) (f : A) (W : Vector A)
    (hf : FaceMultiplier T ρ f) (hW : ∀ i, FaceMultiplier T ρ (W i))
    (hdiv : div calculus W = 0) :
    (∫ x in Set.Icc (0 : X) (fun _ => T),
      ∑ i, star ((partialDer i f).val x) * (W i).val x) = 0 := by
  let flux : Vector A := fun i => conjugate f * W i
  have hfperiod (i : Axis) (y : Fin 2 → ℝ) :
      (flux i).val (i.insertNth T y) = (flux i).val (i.insertNth 0 y) := by
    change star (f.val _) * (W i).val _ = star (f.val _) * (W i).val _
    rw [hf i y, hW i i y, star_mul]
    calc
      _ = (star (ρ i) * ρ i) * (star (f.val (i.insertNth 0 y)) * (W i).val (i.insertNth 0 y)) := by ring
      _ = _ := by rw [hρ, one_mul]
  have hprod : div calculus flux = ∑ i, conjugate (partialDer i f) * W i := by
    have h := congrArg (fun z : A => conjugate f * z) hdiv
    change conjugate f * (∑ i, partialDer i (W i)) = conjugate f * 0 at h
    rw [Finset.mul_sum, mul_zero] at h
    change (∑ i, partialDer i (conjugate f * W i)) = _
    simp only [Derivation.leibniz, smul_eq_mul, partial_conjugate, Finset.sum_add_distrib, h, zero_add]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have h := integral_div_zero T hT flux hfperiod
  rw [hprod] at h
  simpa [conjugate] using h


def cellIntegral (T : ℝ) : A →ₗ[ℝ] ℂ where
  toFun f := ∫ x in Set.Icc (0 : X) (fun _ => T), f.val x
  map_add' f g := integral_add ((smooth f).continuous.continuousOn.integrableOn_compact isCompact_Icc)
    ((smooth g).continuous.continuousOn.integrableOn_compact isCompact_Icc)
  map_smul' r f := integral_smul r f.val

def energyForm (T : ℝ) (w : Vector A) (i : Axis) (F G : Vector A) : ℝ :=
  (cellIntegral T (conjugate (F i) * (w i * G i))).re

theorem energyForm_symmetric {T : ℝ} (w : Vector A) (hreal : ∀ i x, star ((w i).val x) = (w i).val x)
    (i : Axis) (F G : Vector A) : energyForm T w i F G = energyForm T w i G F := by
  have hc : ∀ a : A, cellIntegral T (conjugate a) = star (cellIntegral T a) := by
    intro a
    exact integral_conj
  have hv : conjugate (conjugate (F i) * (w i * G i)) = conjugate (G i) * (w i * F i) := by
    apply Subtype.ext
    funext x
    change star (star ((F i).val x) * ((w i).val x * (G i).val x)) = _
    simp only [star_mul, star_star, hreal]
    change (star ((G i).val x) * (w i).val x) * (F i).val x =
      star ((G i).val x) * ((w i).val x * (F i).val x)
    ring
  rw [energyForm, energyForm, ← hv, hc]
  rfl

theorem energyForm_nonneg {T : ℝ} (w : Vector A)
    (hpos : ∀ i x, 0 ≤ ((w i).val x).re) (i : Axis) (F : Vector A) :
    0 ≤ energyForm T w i F F := by
  let a := conjugate (F i) * (w i * F i)
  have hint := (smooth a).continuous.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_Icc : IsCompact (Set.Icc (0 : X) (fun _ => T)))
  change 0 ≤ RCLike.re (∫ x in Set.Icc (0 : X) (fun _ => T), a.val x)
  rw [← integral_re hint]
  apply integral_nonneg
  intro x
  change 0 ≤ (star ((F i).val x) * ((w i).val x * (F i).val x)).re
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_nonneg (hpos i x) (sq_nonneg ((F i).val x).re),
    mul_nonneg (hpos i x) (sq_nonneg ((F i).val x).im)]

theorem energyForm_compression {T : ℝ} (hT : 0 ≤ T) {ρ : Vector ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) (l : Vector ℝ) (w : Vector A) (F G : Vector A) (f : A)
    (hf : FaceMultiplier T ρ f) (hW : ∀ i, FaceMultiplier T ρ (w i * G i))
    (hdiv : div calculus (fun i => w i * G i) = 0) :
    (∑ i, energyForm T w i (diag l F + grad calculus f) G) =
      ∑ i, l i * energyForm T w i F G := by
  have horth := gradient_orthogonal T hT hρ f _ hf hW hdiv
  have hz : cellIntegral T (∑ i, conjugate (partialDer i f) * (w i * G i)) = 0 := by
    simpa only [Fin.sum_univ_three] using horth
  have hzero : (∑ i, (cellIntegral T (conjugate (partialDer i f) * (w i * G i))).re) = 0 := by
    have hh := congrArg Complex.re hz
    simpa [map_sum] using hh
  have terms (i : Axis) :
      conjugate ((diag l F + grad calculus f) i) * (w i * G i) =
        l i • (conjugate (F i) * (w i * G i)) +
        conjugate (partialDer i f) * (w i * G i) := by
    apply Subtype.ext
    funext x
    change star (((l i : ℂ) * (F i).val x) + (partialDer i f).val x) * ((w i).val x * (G i).val x) =
      l i • (star ((F i).val x) * ((w i).val x * (G i).val x)) +
      star ((partialDer i f).val x) * ((w i).val x * (G i).val x)
    simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Algebra.smul_def]
    change _ = (l i : ℂ) * _ + _
    ring
  simp only [energyForm, terms, map_add, map_smul, Complex.add_re, Complex.real_smul,
    Complex.re_ofReal_mul, Finset.sum_add_distrib, hzero, add_zero]


end
end Smooth

end Maxwell.Separation
