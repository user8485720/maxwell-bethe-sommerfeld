import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Fourier symbols on electric 1-forms and magnetic 2-forms

On the mode `exp (I * q · x)` the exterior derivative has symbol `I * (q ∧ ·)`
and its Euclidean formal adjoint has symbol `-I * ι_q`.
Magnetic 2-forms are represented by their skew coefficients on all ordered pairs.
-/

open scoped BigOperators

noncomputable section

namespace MaxwellND.Symbol

variable {n : ℕ}

abbrev Electric (n : ℕ) := Fin n → ℂ

/-- Ordered coefficients of a complex alternating 2-form. -/
def Magnetic (n : ℕ) := {B : Fin n → Fin n → ℂ // ∀ i j, B j i = -B i j}

abbrev Wavevector (n : ℕ) := Fin n → ℝ

/-- The real wavevector component viewed in the complex field. -/
def component (q : Wavevector n) (i : Fin n) : ℂ := q i

def normSq (q : Wavevector n) : ℝ := ∑ i, (q i)^2

def longitudinal (q : Wavevector n) (E : Electric n) : ℂ :=
  ∑ i, component q i * E i

/-- Coefficients of `q ∧ E`. -/
def wedgeElectric (q : Wavevector n) (E : Electric n) : Magnetic n :=
  ⟨fun i j => component q i * E j - component q j * E i, by
    intro i j
    ring⟩

/-- Coefficients of `ι_q B`. -/
def contractMagnetic (q : Wavevector n) (B : Magnetic n) : Electric n :=
  fun j => ∑ i, component q i * B.val i j

/-- Coefficients of `q ∧ B`. -/
def wedgeMagnetic (q : Wavevector n) (B : Magnetic n) (i j k : Fin n) : ℂ :=
  component q i * B.val j k - component q j * B.val i k + component q k * B.val i j

/-- The exterior derivative on electric Fourier modes. -/
def dElectric (q : Wavevector n) (E : Electric n) : Magnetic n :=
  ⟨fun i j => Complex.I * (wedgeElectric q E).val i j, by
    intro i j
    change Complex.I * (wedgeElectric q E).val j i =
      -(Complex.I * (wedgeElectric q E).val i j)
    rw [(wedgeElectric q E).property i j, mul_neg]⟩

/-- The codifferential on magnetic Fourier modes. -/
def deltaMagnetic (q : Wavevector n) (B : Magnetic n) : Electric n :=
  fun j => -Complex.I * contractMagnetic q B j

/-- The exterior derivative on magnetic Fourier modes. -/
def dMagnetic (q : Wavevector n) (B : Magnetic n) (i j k : Fin n) : ℂ :=
  Complex.I * wedgeMagnetic q B i j k

/-- The codifferential on an ordered array of 3-form coefficients. -/
def deltaThree (q : Wavevector n) (T : Fin n → Fin n → Fin n → ℂ)
    (j k : Fin n) : ℂ :=
  -Complex.I * ∑ i, component q i * T i j k

theorem normSq_cast (q : Wavevector n) :
    (normSq q : ℂ) = ∑ i, component q i ^ 2 := by
  simp [normSq, component]

theorem electric_delta_d (q : Wavevector n) (E : Electric n) (j : Fin n) :
    deltaMagnetic q (dElectric q E) j =
      (normSq q : ℂ) * E j - component q j * longitudinal q E := by
  rw [normSq_cast]
  simp only [deltaMagnetic, contractMagnetic, dElectric, wedgeElectric, longitudinal,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination
    (-component q i ^ 2 * E j + component q i * component q j * E i) * Complex.I_sq

theorem electric_delta_d_of_transverse (q : Wavevector n) (E : Electric n)
    (htransverse : longitudinal q E = 0) (j : Fin n) :
    deltaMagnetic q (dElectric q E) j = (normSq q : ℂ) * E j := by
  rw [electric_delta_d, htransverse, mul_zero, sub_zero]

/-- The magnetic mode obtained by differentiating an electric mode is closed. -/
theorem magnetic_d_dElectric (q : Wavevector n) (E : Electric n) (i j k : Fin n) :
    dMagnetic q (dElectric q E) i j k = 0 := by
  simp only [dMagnetic, wedgeMagnetic, dElectric, wedgeElectric]
  ring

theorem magnetic_hodge (q : Wavevector n) (B : Magnetic n) (j k : Fin n) :
    (dElectric q (deltaMagnetic q B)).val j k +
      deltaThree q (dMagnetic q B) j k = (normSq q : ℂ) * B.val j k := by
  rw [normSq_cast]
  simp only [dElectric, deltaMagnetic, contractMagnetic, wedgeElectric, deltaThree,
    dMagnetic, wedgeMagnetic, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination (-component q i ^ 2 * B.val j k) * Complex.I_sq

/-- On closed magnetic modes the curl-curl symbol is scalar multiplication. -/
theorem magnetic_d_delta_of_closed (q : Wavevector n) (B : Magnetic n)
    (hclosed : ∀ i j k, dMagnetic q B i j k = 0) (j k : Fin n) :
    (dElectric q (deltaMagnetic q B)).val j k = (normSq q : ℂ) * B.val j k := by
  simpa [deltaThree, hclosed] using magnetic_hodge q B j k

end MaxwellND.Symbol

#print axioms MaxwellND.Symbol.electric_delta_d
#print axioms MaxwellND.Symbol.magnetic_hodge
#print axioms MaxwellND.Symbol.magnetic_d_delta_of_closed
