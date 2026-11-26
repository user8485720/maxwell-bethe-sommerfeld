import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic

/-! The poles are at the D+1 distinct integer axes 0,...,D. -/
namespace MaxwellND
open Set
noncomputable section

def axisValue {D : ℕ} (i : Fin (D+1)) : ℝ := i.val

def chamber (D : ℕ) (j : Fin D) (τ : ℝ) : Set ℝ :=
  Icc ((j.val : ℝ) + τ) ((j.val : ℝ) + 1 - τ)

theorem axisValue_bounds {D : ℕ} (i : Fin (D+1)) :
    0 ≤ axisValue i ∧ axisValue i ≤ (D:ℝ) := by
  have hi : i.val ≤ D := Nat.lt_succ_iff.mp i.isLt
  exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hi⟩

theorem axisValue_distance {D : ℕ} {t : ℝ} (ht : t ∈ Icc 0 (D:ℝ)) (i : Fin (D+1)) :
    |t-axisValue i| ≤ D := by
  obtain ⟨ha,hb⟩ := axisValue_bounds i
  exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem axisValue_separation {D : ℕ} (m i : Fin (D+1)) (hne : i ≠ m) :
    1 ≤ |axisValue m-axisValue i| := by
  have h : i.val ≠ m.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne h with hi | hi
  · have H : (i.val:ℝ) + 1 ≤ (m.val:ℝ) := by exact_mod_cast hi
    unfold axisValue
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have H : (m.val:ℝ) + 1 ≤ (i.val:ℝ) := by exact_mod_cast hi
    unfold axisValue
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem pole_or_chamber {D : ℕ} {t τ : ℝ} (hτ : 0 < τ) (ht : t ∈ Icc 0 (D:ℝ)) :
    (∃ m : Fin (D+1), |t-axisValue m| ≤ τ) ∨ ∃ j : Fin D, t ∈ chamber D j τ := by
  by_cases h : ∃ m : Fin (D+1), |t-axisValue m| ≤ τ
  · exact Or.inl h
  right
  let j := ⌊t⌋₊
  have hlo : (j:ℝ) ≤ t := Nat.floor_le ht.1
  have hhi : t < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hlast : t < D := by
    apply lt_of_le_of_ne ht.2
    intro he
    apply h
    exact ⟨Fin.last D, by simp [axisValue, he, hτ.le]⟩
  have hj : j < D := by exact_mod_cast (hlo.trans_lt hlast)
  have hleft := lt_of_not_ge (fun hc => h ⟨⟨j, by omega⟩, hc⟩ :
    ¬ |t-axisValue (D:=D) ⟨j,by omega⟩| ≤ τ)
  have hright := lt_of_not_ge (fun hc => h ⟨⟨j+1, by omega⟩, hc⟩ :
    ¬ |t-axisValue (D:=D) ⟨j+1,by omega⟩| ≤ τ)
  change τ < |t-(j:ℝ)| at hleft
  change τ < |t-((j+1:ℕ):ℝ)| at hright
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)] at hleft
  rw [Nat.cast_succ, abs_of_nonpos (sub_nonpos.mpr hhi.le)] at hright
  exact ⟨⟨j,hj⟩, by constructor <;> dsimp [chamber] <;> linarith⟩

theorem chamber_bounds {D : ℕ} (j : Fin D) {τ : ℝ} (hτ : 0 < τ) :
    (∀ t ∈ chamber D j τ, ∀ u ∈ chamber D j τ, |t-u| ≤ 1) ∧
    (∀ t ∈ chamber D j τ, ∀ i : Fin (D+1), τ ≤ |t-axisValue i|) ∧
    (∀ t ∈ chamber D j τ, ∀ i : Fin (D+1), |t-axisValue i| ≤ D) ∧
    (∀ t ∈ chamber D j τ, ∀ u ∈ chamber D j τ, ∀ i : Fin (D+1),
      0 < (t-axisValue i)*(u-axisValue i)) := by
  have bounds (t : ℝ) (ht : t ∈ chamber D j τ) :
      (j.val:ℝ)+τ ≤ t ∧ t ≤ (j.val:ℝ)+1-τ := ht
  have hj : (j.val:ℝ)+1 ≤ (D:ℝ) := by exact_mod_cast j.isLt
  have side (t : ℝ) (ht : t ∈ chamber D j τ) (i : Fin (D+1)) :
      (i.val ≤ j.val → τ ≤ t-axisValue i) ∧ (j.val < i.val → t-axisValue i ≤ -τ) := by
    obtain ⟨hl,hr⟩ := bounds t ht
    constructor
    · intro hi
      have H : (i.val:ℝ) ≤ (j.val:ℝ) := Nat.cast_le.mpr hi
      unfold axisValue
      linarith
    · intro hi
      have H : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast hi
      unfold axisValue
      linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht u hu
    obtain ⟨h1,h2⟩ := bounds t ht
    obtain ⟨h3,h4⟩ := bounds u hu
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro t ht i
    rcases le_or_gt i.val j.val with h|h
    · exact ((side t ht i).1 h).trans (le_abs_self _)
    · linarith [(side t ht i).2 h, neg_le_abs (t-axisValue i)]
  · intro t ht i
    obtain ⟨h1,h2⟩ := bounds t ht
    exact axisValue_distance ⟨by linarith [Nat.cast_nonneg (α:=ℝ) j.val], by linarith⟩ i
  · intro t ht u hu i
    rcases le_or_gt i.val j.val with h|h
    · exact mul_pos (hτ.trans_le ((side t ht i).1 h)) (hτ.trans_le ((side u hu i).1 h))
    · exact mul_pos_of_neg_of_neg (((side t ht i).2 h).trans_lt (neg_neg_of_pos hτ))
        (((side u hu i).2 h).trans_lt (neg_neg_of_pos hτ))
end
end MaxwellND
