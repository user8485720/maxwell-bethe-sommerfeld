import Mathlib

/-! Coordinate differential identities for Maxwell separation in any finite dimension. -/

namespace MaxwellND

abbrev Vector (n : ℕ) (A : Type*) := Fin n → A

variable {n : ℕ}

structure PartialDerivatives (n : ℕ) (A : Type*) [CommRing A] [Algebra ℝ A] where
  partialD : Fin n → Derivation ℝ A A
  commute : ∀ i j f, partialD i (partialD j f) = partialD j (partialD i f)

section Differential

variable {A : Type*} [CommRing A] [Algebra ℝ A]
variable (P : PartialDerivatives n A)

abbrev c (r : ℝ) : A := algebraMap ℝ A r

def grad (f : A) : Vector n A := fun i => P.partialD i f
def div (F : Vector n A) : A := ∑ i, P.partialD i (F i)
def lap (f : A) : A := ∑ i, P.partialD i (P.partialD i f)

/-- The coordinate exterior derivative of an electric one-form. -/
def exteriorOne (F : Vector n A) (i j : Fin n) : A :=
  P.partialD i (F j) - P.partialD j (F i)

/-- The codifferential of the exterior derivative, in coordinates. -/
def electricOperator (F : Vector n A) : Vector n A :=
  fun i => ∑ j, P.partialD j (exteriorOne P F i j)

theorem electricOperator_components (F : Vector n A) (i : Fin n) :
    electricOperator P F i = P.partialD i (div P F) - lap P (F i) := by
  simp only [electricOperator, exteriorOne, div, lap, map_sub, map_sum, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => P.commute j i (F j)

theorem div_electricOperator (F : Vector n A) : div P (electricOperator P F) = 0 := by
  simp only [div, electricOperator_components, lap, map_sum, map_sub, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [P.commute j i (F i), P.commute j i (P.partialD j (F i))]

theorem electricOperator_add (F G : Vector n A) :
    electricOperator P (F + G) = electricOperator P F + electricOperator P G := by
  funext i
  simp only [electricOperator_components, div, lap, Pi.add_apply, map_add, Finset.sum_add_distrib]
  abel

theorem electricOperator_grad (f : A) : electricOperator P (grad P f) = 0 := by
  funext i
  simp only [electricOperator, exteriorOne, grad, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [P.commute i j, sub_self, map_zero]

/-- Multiplication by a constant diagonal matrix. -/
def diag (l : Vector n ℝ) (F : Vector n A) : Vector n A := fun i => c (l i) * F i

def potentialSum (V : Vector n A) : A := ∑ i, V i
def base (E : ℝ) (l : Vector n ℝ) (V : Vector n A) : A := c E - ∑ i, c (l i) * V i
def dielectric (B C : A) (l : Vector n ℝ) (i : Fin n) : A := B + c (l i) * C
def mulD (B C : A) (l : Vector n ℝ) (F : Vector n A) : Vector n A :=
  fun i => dielectric B C l i * F i

/-- Potentials vary only in their corresponding coordinate. -/
def Axial (V : Vector n A) : Prop := ∀ i j, i ≠ j → P.partialD i (V j) = 0

theorem axial_derivative (l : Vector n ℝ) (E : ℝ) (V : Vector n A) (hV : Axial P V) (i : Fin n) :
    P.partialD i (base E l V) + c (l i) * P.partialD i (potentialSum V) = 0 := by
  have hsum : (∑ j, P.partialD i (V j)) = P.partialD i (V i) :=
    Finset.sum_eq_single i (fun j _ hj => hV i j (Ne.symm hj)) (by simp)
  have hweighted : (∑ j, c (l j) * P.partialD i (V j)) = c (l i) * P.partialD i (V i) :=
    Finset.sum_eq_single i (fun j _ hj => by rw [hV i j (Ne.symm hj), mul_zero]) (by simp)
  simp [base, potentialSum, Derivation.leibniz, smul_eq_mul, hsum, hweighted]

/-- The Maxwell equation forces the weighted divergence to vanish. -/
theorem div_dielectric_zero {B C : A} {l : Vector n ℝ} {F : Vector n A}
    (hF : electricOperator P F = mulD B C l F) : div P (mulD B C l F) = 0 := by
  rw [← hF]
  exact div_electricOperator P _

theorem weighted_divergence (B C : A) (l : Vector n ℝ) (F : Vector n A)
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
theorem exists_divergence_potential {B C : A} {l : Vector n ℝ} {F : Vector n A}
    (hB : IsUnit B) (hax : ∀ i, P.partialD i B + c (l i) * P.partialD i C = 0)
    (hF : electricOperator P F = mulD B C l F) :
    ∃ f : A, div P F = -(C*f) ∧ div P (diag l F) = B*f := by
  obtain ⟨u, rfl⟩ := hB
  have hw := div_dielectric_zero P hF
  rw [weighted_divergence P _ _ _ _ hax] at hw
  refine ⟨(↑u⁻¹ : A) * div P (diag l F), ?_, ?_⟩
  · have h := congrArg (fun x : A => (↑u⁻¹ : A) * x) hw
    simp only [mul_add, ← mul_assoc, Units.inv_mul, one_mul, mul_zero] at h
    linear_combination h
  · simp [← mul_assoc]

theorem electricOperator_commutator (l : Vector n ℝ) (F : Vector n A) (i : Fin n) :
    electricOperator P (diag l F) i - c (l i) * electricOperator P F i =
      P.partialD i (div P (diag l F)) - c (l i) * P.partialD i (div P F) := by
  rw [electricOperator_components, electricOperator_components]
  simp only [lap, diag, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul,
    mul_zero, add_zero, ← Finset.mul_sum]
  ring

/-- T F = L F + grad f is again an electric Maxwell solution. -/
theorem hidden_symmetry {B C f : A} {l : Vector n ℝ} {F : Vector n A}
    (hax : ∀ i, P.partialD i B + c (l i) * P.partialD i C = 0)
    (hF : electricOperator P F = mulD B C l F)
    (hdiv : div P F = -(C*f)) (hdivL : div P (diag l F) = B*f) :
    electricOperator P (diag l F + grad P f) = mulD B C l (diag l F + grad P f) := by
  rw [electricOperator_add, electricOperator_grad, add_zero]
  funext i
  have hc := electricOperator_commutator P l F i
  rw [hF, hdivL, hdiv] at hc
  simp only [map_neg, Derivation.leibniz, smul_eq_mul, mulD, dielectric] at hc
  simp only [mulD, dielectric, Pi.add_apply, diag, grad]
  linear_combination hc + f * hax i

/-- Components of the hidden-symmetry eigenvector equation. -/
def EigenComponents (l : Vector n ℝ) (t : ℝ) (F : Vector n A) (f : A) : Prop :=
  ∀ i, c (t - l i) * F i = P.partialD i f

theorem eigen_components {l : Vector n ℝ} {t : ℝ} {F : Vector n A} {f : A}
    (h : diag l F + grad P f = t • F) : EigenComponents P l t F f := by
  intro i
  have h' := congrFun h i
  simp only [Pi.add_apply, diag, grad, Pi.smul_apply, Algebra.smul_def] at h'
  simp only [c, map_sub]
  linear_combination -h'

def axialOperator (V : Vector n A) (l : Vector n ℝ) (t : ℝ) (i : Fin n) (g : A) : A :=
  -(P.partialD i (P.partialD i g)) - c (t - l i) * V i * g

theorem axial_on_eigenvector {l : Vector n ℝ} {t : ℝ} {F : Vector n A} {f : A}
    (V : Vector n A) (h : EigenComponents P l t F f) (i : Fin n) :
    axialOperator P V l t i f = -c (t-l i) * (P.partialD i (F i) + V i * f) := by
  have hd := congrArg (P.partialD i) (h i)
  simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_algebraMap, mul_zero, add_zero] at hd
  rw [axialOperator, ← hd]
  ring

/-- Sum of the scalar Schrödinger operators, valid also at a pole. -/
theorem scalar_energy_equation {l : Vector n ℝ} {E t : ℝ} {V F : Vector n A} {f : A}
    (h : EigenComponents P l t F f)
    (hdiv : div P F = -(potentialSum V * f)) (hdivL : div P (diag l F) = base E l V * f) :
    (∑ i, axialOperator P V l t i f) = c E * f := by
  calc
    _ = -c t * (div P F + potentialSum V * f) +
        div P (diag l F) + (∑ i, c (l i) * V i) * f := by
      simp only [axial_on_eigenvector P V h, div, potentialSum, diag, Derivation.leibniz,
        Derivation.map_algebraMap, smul_eq_mul, mul_zero, add_zero, map_sub, Finset.sum_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = c E * f := by rw [hdiv, neg_add_cancel, mul_zero, zero_add, hdivL, base]; ring

private theorem inverse_constant {d : ℝ} (hd : d ≠ 0) (x : A) :
    c d⁻¹ * (c d * x) = x := by
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]

/-- Away from the poles an eigenfield yields a nonzero scalar solving both equations. -/
theorem regular_scalar_equations {l : Vector n ℝ} {E t : ℝ} {V F : Vector n A} {f : A}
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
  · have hterm (i : Fin n) :
        c (t-l i)⁻¹ * axialOperator P V l t i f = -(P.partialD i (F i) + V i * f) := by
      rw [axial_on_eigenvector P V h, neg_mul, mul_neg, inverse_constant (sub_ne_zero.mpr (hreg i))]
    simp only [hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    change -(div P F + potentialSum V * f) = 0
    rw [hdiv, neg_add_cancel, neg_zero]

omit [Algebra ℝ A] in
private theorem erase_axis (a : Fin n → A) (m : Fin n) (hm : a m = 0) :
    (∑ i ∈ Finset.univ.erase m, a i) = ∑ i, a i := by
  have hh := Finset.sum_erase_add (s := Finset.univ) a (Finset.mem_univ m)
  simpa only [hm, add_zero] using hh

/-- At t=l_m, either f or the longitudinal field component is a nonzero solution of
the transverse sum equation. The second branch includes modes for which f vanishes. -/
theorem pole_scalar_equation_with_witness {l : Vector n ℝ} {E : ℝ} {V F : Vector n A} {f : A}
    (m : Fin n) (hl : Function.Injective l) (hF : F ≠ 0)
    (hMax : electricOperator P F = mulD (base E l V) (potentialSum V) l F)
    (h : EigenComponents P l (l m) F f)
    (hdiv : div P F = -(potentialSum V * f)) (hdivL : div P (diag l F) = base E l V * f) :
    ∃ g : A, (g = f ∨ g = F m) ∧ g ≠ 0 ∧ P.partialD m g = 0 ∧
      (∑ i ∈ Finset.univ.erase m, axialOperator P V l (l m) i g) = c E * g := by
  have hm (g : A) (hg : P.partialD m g = 0) : axialOperator P V l (l m) m g = 0 := by
    simp [axialOperator, hg]
  by_cases hf : f = 0
  · subst f
    have hout (j : Fin n) (hj : j ≠ m) : F j = 0 := by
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
      rw [electricOperator_components, hdiv0, map_zero, zero_sub] at he
      calc
        _ = -(lap P (F m)) - (∑ i, c (l m - l i) * V i) * F m := by
          simp [axialOperator, lap, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_mul]
        _ = c E * F m := by
          rw [he]
          simp only [mulD, dielectric, base, potentialSum, map_sub, sub_mul,
            Finset.sum_sub_distrib, Finset.mul_sum]
          ring
  · have hdm : P.partialD m f = 0 := by simpa using (h m).symm
    refine ⟨f, Or.inl rfl, hf, hdm, ?_⟩
    rw [erase_axis _ m (hm _ hdm)]
    exact scalar_energy_equation P h hdiv hdivL

theorem pole_scalar_equation {l : Vector n ℝ} {E : ℝ} {V F : Vector n A} {f : A}
    (m : Fin n) (hl : Function.Injective l) (hF : F ≠ 0)
    (hMax : electricOperator P F = mulD (base E l V) (potentialSum V) l F)
    (h : EigenComponents P l (l m) F f)
    (hdiv : div P F = -(potentialSum V * f)) (hdivL : div P (diag l F) = base E l V * f) :
    ∃ g : A, g ≠ 0 ∧ P.partialD m g = 0 ∧
      (∑ i ∈ Finset.univ.erase m, axialOperator P V l (l m) i g) = c E * g := by
  obtain ⟨g, _, h₁, h₂, h₃⟩ := pole_scalar_equation_with_witness P m hl hF hMax h hdiv hdivL
  exact ⟨g, h₁, h₂, h₃⟩

/-- Joint coefficient data. The completeness and diagonalization assertions below are
interfaces for the one-dimensional Floquet expansion on a fixed Bloch domain U. -/
structure ProductModes (V : Vector n A) (l : Vector n ℝ) (t : ℝ)
    (U : Submodule ℝ A) (J : Type*) where
  coeff : J → A →ₗ[ℝ] ℂ
  levels : J → Vector n ℝ
  detects : ∀ f ∈ U, f ≠ 0 → ∃ j, coeff j f ≠ 0
  diagonal : ∀ f ∈ U, ∀ j i,
    coeff j (axialOperator P V l t i f) = (levels j i : ℂ) * coeff j f

private theorem coeff_constant (q : A →ₗ[ℝ] ℂ) (r : ℝ) (f : A) :
    q (c r * f) = (r : ℂ) * q f := by
  rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
  rfl

theorem regular_levels {V : Vector n A} {l : Vector n ℝ} {E t : ℝ}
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

theorem pole_levels {V : Vector n A} {l : Vector n ℝ} {E : ℝ} (m : Fin n)
    {U : Submodule ℝ A} {J : Type*} (modes : ProductModes P V l (l m) U J)
    {g : A} (hg : g ∈ U) (hne : g ≠ 0)
    (hE : (∑ i ∈ Finset.univ.erase m, axialOperator P V l (l m) i g) = c E * g) :
    ∃ j, (∑ i ∈ Finset.univ.erase m, modes.levels j i) = E := by
  obtain ⟨j, hj⟩ := modes.detects g hg hne
  have h' := congrArg (modes.coeff j) hE
  simp only [map_sum, modes.diagonal _ hg, coeff_constant, ← Finset.sum_mul] at h'
  have := mul_right_cancel₀ hj h'
  exact ⟨j, by exact_mod_cast this⟩

/-- The same nonzero product coefficient sees both the energy and the zero pole level. -/
theorem pole_joint_levels {V : Vector n A} {l : Vector n ℝ} {E : ℝ} (m : Fin n)
    {U : Submodule ℝ A} {J : Type*} (modes : ProductModes P V l (l m) U J)
    {g : A} (hg : g ∈ U) (hne : g ≠ 0) (hm : P.partialD m g = 0)
    (hE : (∑ i ∈ Finset.univ.erase m, axialOperator P V l (l m) i g) = c E * g) :
    ∃ j, (∑ i, modes.levels j i) = E ∧ modes.levels j m = 0 := by
  obtain ⟨j, hj⟩ := modes.detects g hg hne
  have hop : axialOperator P V l (l m) m g = 0 := by simp [axialOperator, hm]
  have hzero := modes.diagonal g hg j m
  rw [hop, map_zero] at hzero
  have hlevel := (mul_eq_zero.mp hzero.symm).resolve_right hj
  have hfull := (erase_axis _ m hop).symm.trans hE
  have hs := congrArg (modes.coeff j) hfull
  simp only [map_sum, modes.diagonal _ hg, coeff_constant, ← Finset.sum_mul] at hs
  refine ⟨j, ?_, ?_⟩
  · exact_mod_cast mul_right_cancel₀ hj hs
  · exact_mod_cast hlevel

end Differential

/-- Integer-spaced diagonal entries, starting at zero. -/
def principalAxes : Vector n ℝ := fun i => (i.val : ℝ)

theorem principalAxes_injective : Function.Injective (principalAxes (n := n)) := by
  intro i j hij
  apply Fin.ext
  change (i.val : ℝ) = (j.val : ℝ) at hij
  exact_mod_cast hij

theorem principalAxes_mem (i : Fin n) :
    0 ≤ principalAxes i ∧ principalAxes i ≤ ((n - 1 : ℕ) : ℝ) := by
  change 0 ≤ (i.val : ℝ) ∧ (i.val : ℝ) ≤ ((n - 1 : ℕ) : ℝ)
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast (show i.val ≤ n - 1 by have := i.isLt; omega)⟩

/-- Ellipticity of the augmented Maxwell symbol. The double sum counts each
component of the cross product twice, hence the factor 1/2. -/
theorem principal_symbol_pos (b ξ : Vector n ℝ) (u : Vector n ℂ) (hb : ∀ i, 0 < b i)
    (hξ : ξ ≠ 0) (hu : u ≠ 0) :
    0 < (∑ i, ∑ j, ‖(ξ i : ℂ)*u j - (ξ j : ℂ)*u i‖^2)/2 +
        ‖∑ i, ((b i * ξ i : ℝ) : ℂ) * u i‖^2 := by
  by_contra! h
  have hnn (i : Fin n) : 0 ≤ ∑ j, ‖(ξ i : ℂ)*u j - (ξ j : ℂ)*u i‖^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hn : 0 ≤ ∑ i, ∑ j, ‖(ξ i : ℂ)*u j - (ξ j : ℂ)*u i‖^2 :=
    Finset.sum_nonneg (fun i _ => hnn i)
  have hdot : (∑ i, ((b i * ξ i : ℝ) : ℂ) * u i) = 0 := by
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖∑ i, ((b i * ξ i : ℝ) : ℂ) * u i‖]
  have hc (i j : Fin n) : (ξ i : ℂ)*u j - (ξ j : ℂ)*u i = 0 := by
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

/-- A finite-dimensional compression of a real diagonal has an eigenvalue in the
range of its diagonal bounds. -/
theorem compression_eigenpair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Nontrivial H] (S : H →ₗ[ℝ] H)
    (l : Vector n ℝ) {a b : ℝ} (hl : ∀ i, a ≤ l i ∧ l i ≤ b)
    (Q : Fin n → H → H → ℝ) (hsym : ∀ i f g, Q i f g = Q i g f)
    (hpos : ∀ i f, 0 ≤ Q i f f)
    (hid : ∀ f g, ⟪f,g⟫_ℝ = ∑ i, Q i f g)
    (hS : ∀ f g, ⟪S f,g⟫_ℝ = ∑ i, l i * Q i f g) :
    ∃ t : ℝ, a ≤ t ∧ t ≤ b ∧ ∃ F : H, F ≠ 0 ∧ S F = t • F := by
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
  have hlower : a * (∑ i, Q i F F) ≤ ∑ i, l i * Q i F F := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hl i).1 (hpos i F)
  have hupper : (∑ i, l i * Q i F F) ≤ b * ∑ i, Q i F F := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hl i).2 (hpos i F)
  rw [← hid F F, ← he] at hlower hupper
  exact ⟨t, le_of_mul_le_mul_right hlower hnorm,
    le_of_mul_le_mul_right hupper hnorm, F, hne, heig⟩


namespace Smooth
noncomputable section
open scoped ContDiff

abbrev X (n : ℕ) := Fin n → ℝ
def functions (n : ℕ) : Subalgebra ℝ (X n → ℂ) where
  carrier := {u | ContDiff ℝ ∞ u}
  mul_mem' {f g} hf hg := (show ContDiff ℝ ∞ f from hf).mul (show ContDiff ℝ ∞ g from hg)
  add_mem' {f g} hf hg := (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  algebraMap_mem' r := by
    change ContDiff ℝ ∞ (fun _ : X n => (r : ℂ))
    exact contDiff_const

abbrev A (n : ℕ) := ↥(functions n)
def dir (i : Fin n) : X n := Pi.single i 1

theorem smooth (u : (A n)) : ContDiff ℝ ∞ (u : X n → ℂ) := u.property

def partialF (i : Fin n) (u : (A n)) : (A n) :=
  ⟨fun x => (fderiv ℝ (u : X n → ℂ) x) (dir i),
   ((smooth u).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩

theorem differentiable (u : (A n)) (x : X n) : DifferentiableAt ℝ (u : X n → ℂ) x :=
  ((smooth u).differentiable (by simp)) x

def partialDer (i : Fin n) : Derivation ℝ (A n) (A n) where
  toFun := partialF i
  map_add' u v := by
    apply Subtype.ext
    funext x
    change fderiv ℝ ((u : X n → ℂ) + v.val) x (dir i) = _
    rw [fderiv_add (differentiable u x) (differentiable v x)]
    rfl
  map_smul' r u := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (r • (u : X n → ℂ)) x (dir i) = _
    rw [fderiv_const_smul (differentiable u x)]
    rfl
  map_one_eq_zero' := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (fun _ : X n => (1 : ℂ)) x (dir i) = 0
    simp
  leibniz' u v := by
    apply Subtype.ext
    funext x
    change fderiv ℝ ((u : X n → ℂ) * v.val) x (dir i) =
      u.val x * (fderiv ℝ v.val x) (dir i) + v.val x * (fderiv ℝ u.val x) (dir i)
    rw [fderiv_mul (differentiable u x) (differentiable v x)]
    rfl

theorem eval_second (f : (A n)) (x : X n) (i j : Fin n) :
    fderiv ℝ (fun y => fderiv ℝ f.val y (dir j)) x (dir i) =
    fderiv ℝ (fderiv ℝ f.val) x (dir i) (dir j) := by
  have hh := ((smooth f).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  rw [fderiv_clm_apply (hh x) (differentiableAt_const (dir j))]
  simp

theorem mixed (i j : Fin n) (f : (A n)) : partialDer i (partialDer j f) = partialDer j (partialDer i f) := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (fun y => fderiv ℝ f.val y (dir j)) x (dir i) =
    fderiv ℝ (fun y => fderiv ℝ f.val y (dir i)) x (dir j)
  rw [eval_second, eval_second]
  exact ((smooth f).contDiffAt.isSymmSndFDerivAt (by simpa using (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))) _ _
/-- The abstract calculus realized by ordinary coordinate derivatives on smooth complex fields. -/
def calculus (n : ℕ) : PartialDerivatives n (A n) where
  partialD := partialDer
  commute := mixed

theorem unit_of_nonzero (u : (A n)) (hu : ∀ x, u.val x ≠ 0) : IsUnit u := by
  let v : (A n) := ⟨fun x => (u.val x)⁻¹, (smooth u).inv hu⟩
  apply isUnit_iff_exists_inv.mpr
  refine ⟨v, ?_⟩
  apply Subtype.ext
  funext x
  exact mul_inv_cancel₀ (hu x)

/-- Pull back a one-dimensional profile along its coordinate projection. -/
def liftAxis (j : Fin n) (v : ℝ → ℂ) (hv : ContDiff ℝ ∞ v) : (A n) :=
  ⟨fun x => v (x j), hv.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff⟩

theorem liftAxis_offDiagonal (i j : Fin n) (hij : i ≠ j) (v : ℝ → ℂ) (hv : ContDiff ℝ ∞ v) :
    partialDer i (liftAxis j v hv) = 0 := by
  apply Subtype.ext
  funext x
  let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j
  change fderiv ℝ (v ∘ (π : X n → ℝ)) x (dir i) = 0
  rw [fderiv_comp x ((hv.differentiable (by simp)) _) (π.differentiableAt), π.fderiv]
  simp [π, dir, Pi.single_eq_of_ne (Ne.symm hij)]

/-- The physical potential in the electric equation contains the squared frequency. -/
def scaledProfile (z : ℝ) (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) : Vector n (A n) :=
  fun i => c z * liftAxis i (fun s => (v s : ℂ)) (Complex.ofRealCLM.contDiff.comp hv)

theorem scaledProfile_axial (z : ℝ) (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) :
    Axial (calculus n) (scaledProfile z v hv) := by
  intro i j hij
  change partialDer i (c z * liftAxis j _ _) = 0
  simp [Derivation.leibniz, liftAxis_offDiagonal i j hij]

theorem scaledProfile_derivative_cancel (z : ℝ) (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (i : Fin n) :
    partialDer i (base z principalAxes (scaledProfile z v hv)) +
      c (principalAxes i) * partialDer i (potentialSum (scaledProfile z v hv)) = 0 :=
  axial_derivative (calculus n) principalAxes z _ (scaledProfile_axial z v hv) i

private def evaluation (x : X n) : A n →+* ℂ where
  toFun u := u.val x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem evaluation_scaledProfile (z : ℝ) (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (x : X n) (j : Fin n) : evaluation x (scaledProfile z v hv j) = (z : ℂ) * v (x j) := rfl

private theorem evaluation_constant (x : X n) (r : ℝ) : evaluation x (c r) = (r : ℂ) := rfl

private theorem evaluation_add (x : X n) (u v : A n) :
    evaluation x (u + v) = evaluation x u + evaluation x v := rfl

private theorem evaluation_sub (x : X n) (u v : A n) :
    evaluation x (u - v) = evaluation x u - evaluation x v := rfl

private theorem evaluation_mul (x : X n) (u v : A n) :
    evaluation x (u * v) = evaluation x u * evaluation x v := rfl

private theorem evaluation_sum (x : X n) (u : Fin n → A n) :
    evaluation x (∑ j, u j) = ∑ j, evaluation x (u j) :=
  map_sum (evaluation x) u Finset.univ

theorem scaledProfile_base_eval (z : ℝ) (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) (x : X n) :
    (base z principalAxes (scaledProfile z v hv)).val x =
      ((z * (1 - ∑ j, principalAxes j * v (x j)) : ℝ) : ℂ) := by
  change evaluation x (base z principalAxes (scaledProfile z v hv)) = _
  simp only [base, evaluation_sub, evaluation_sum, evaluation_mul, evaluation_constant,
    evaluation_scaledProfile,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_sum,
    mul_sub, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem scaledProfile_base_unit {z r : ℝ} (hz : 0 < z) (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hr : 0 ≤ r) (hb : ∀ s, |v s| ≤ r)
    (hsmall : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * r < 1) :
    IsUnit (base z principalAxes (scaledProfile z v hv : Vector n (A n))) := by
  apply unit_of_nonzero
  intro x
  rw [scaledProfile_base_eval]
  have hsum : (∑ j : Fin n, principalAxes j * v (x j)) ≤
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * r := by
    calc
      _ ≤ ∑ _ : Fin n, ((n - 1 : ℕ) : ℝ) * r := by
        apply Finset.sum_le_sum
        intro j _
        exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb _))
          (principalAxes_mem j).1).trans (mul_le_mul_of_nonneg_right (principalAxes_mem j).2 hr)
      _ = _ := by simp [mul_assoc]
  exact_mod_cast (mul_pos hz (sub_pos.mpr (hsum.trans_lt hsmall))).ne'

theorem scaledProfile_dielectric_eval (z : ℝ) (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (i : Fin n) (x : X n) :
    (dielectric (base z principalAxes (scaledProfile z v hv))
        (potentialSum (scaledProfile z v hv)) principalAxes i).val x =
      ((z * (1 + ∑ j, (principalAxes i - principalAxes j) * v (x j)) : ℝ) : ℂ) := by
  change evaluation x (dielectric (base z principalAxes (scaledProfile z v hv))
    (potentialSum (scaledProfile z v hv)) principalAxes i) = _
  simp only [dielectric, base, potentialSum, evaluation_add, evaluation_sub, evaluation_mul, evaluation_sum,
    evaluation_constant, evaluation_scaledProfile, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_sum, mul_add, mul_one, Finset.mul_sum]
  calc
    _ = (z : ℂ) + ((∑ j : Fin n, (principalAxes i : ℂ) * ((z : ℂ) * v (x j))) -
        ∑ j : Fin n, (principalAxes j : ℂ) * ((z : ℂ) * v (x j))) := by ring
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- A physical electric field gives a scalar divergence potential and a second
physical electric field by the hidden symmetry. -/
theorem physical_hidden_symmetry {z r : ℝ} (hz : 0 < z) (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hr : 0 ≤ r) (hb : ∀ s, |v s| ≤ r)
    (hsmall : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * r < 1) (F : Vector n (A n))
    (hEq : ∀ i x, (electricOperator (calculus n) F i).val x =
      ((z * (1 + ∑ j, (principalAxes i - principalAxes j) * v (x j)) : ℝ) : ℂ) *
        (F i).val x) :
    let V := scaledProfile z v hv
    ∃ f : A n, div (calculus n) F = -(potentialSum V * f) ∧
      div (calculus n) (diag principalAxes F) = base z principalAxes V * f ∧
      electricOperator (calculus n) (diag principalAxes F + grad (calculus n) f) =
        mulD (base z principalAxes V) (potentialSum V) principalAxes
          (diag principalAxes F + grad (calculus n) f) := by
  let V : Vector n (A n) := scaledProfile z v hv
  have he : electricOperator (calculus n) F =
      mulD (base z principalAxes V) (potentialSum V) principalAxes F := by
    funext i
    apply Subtype.ext
    funext x
    change _ = (dielectric (base z principalAxes V) (potentialSum V) principalAxes i).val x *
      (F i).val x
    rw [scaledProfile_dielectric_eval z v hv i x]
    exact hEq i x
  have hax := scaledProfile_derivative_cancel (n := n) z v hv
  obtain ⟨f, hf, hfL⟩ := exists_divergence_potential (calculus n)
    (scaledProfile_base_unit hz v hv hr hb hsmall) hax he
  exact ⟨f, hf, hfL, hidden_symmetry (calculus n) hax he hf hfL⟩
end
end Smooth

end MaxwellND
