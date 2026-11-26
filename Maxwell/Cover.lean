import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! # Finite spectral covers on the real energy axis

All endpoints and lengths are real. Overlapping intervals are allowed. The proof
thickens each interval and removes the same margin from the ends of the window.
It yields a closed gap of a specified width, including both endpoints.
-/

namespace Maxwell.Cover

open Set MeasureTheory
open scoped BigOperators

/-- A finite family of closed intervals, possibly overlapping or degenerate. -/
structure Family (ι : Type*) where
  lo : ι → ℝ
  hi : ι → ℝ
  ordered : ∀ i, lo i ≤ hi i

def Family.carrier {ι : Type*} (c : Family ι) : Set ℝ :=
  ⋃ i, Icc (c.lo i) (c.hi i)

def Family.totalLength {ι : Type*} [Fintype ι] (c : Family ι) : ℝ :=
  ∑ i, (c.hi i - c.lo i)

/-- Lebesgue measure accounts for any overlaps only once. -/
theorem Family.volume_le {ι : Type*} [Fintype ι] (c : Family ι) :
    volume c.carrier ≤ ENNReal.ofReal c.totalLength := by
  calc
    volume c.carrier ≤ ∑ i, volume (Icc (c.lo i) (c.hi i)) :=
      measure_iUnion_fintype_le volume _
    _ = ENNReal.ofReal c.totalLength := by
      simp only [Family.totalLength, Real.volume_Icc]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (c.ordered i))]

def Family.pad {ι : Type*} (c : Family ι) (r : ℝ) (hr : 0 ≤ r) : Family ι where
  lo i := c.lo i - r
  hi i := c.hi i + r
  ordered i := by have := c.ordered i; linarith

theorem Family.totalLength_pad {ι : Type*} [Fintype ι] (c : Family ι)
    (r : ℝ) (hr : 0 ≤ r) :
    (c.pad r hr).totalLength = c.totalLength + 2 * Fintype.card ι * r := by
  unfold Family.totalLength
  simp only [Family.pad]
  have split : ∀ i, c.hi i + r - (c.lo i - r) = (c.hi i - c.lo i) + (2*r) :=
    fun i => by ring
  simp_rw [split]
  rw [Finset.sum_add_distrib]
  simp
  ring

/-- If the total interval lengths and the cost of two margins per interval and
one margin at each window endpoint fit in the window, a gap of width `2*r` exists. -/
theorem exists_closed_gap {ι : Type*} [Fintype ι] (c : Family ι)
    {S : Set ℝ} {a b r : ℝ} (hr : 0 < r)
    (hbudget : c.totalLength + 2 * ((Fintype.card ι : ℝ) + 1) * r < b - a)
    (hcover : S ∩ Icc a b ⊆ c.carrier) :
    ∃ x : ℝ, a < x - r ∧ x + r < b ∧ Disjoint (Icc (x-r) (x+r)) S := by
  let p := c.pad r hr.le
  have hlen : p.totalLength < (b-r) - (a+r) := by
    dsimp [p]
    rw [c.totalLength_pad]
    linarith
  have hnonneg : 0 ≤ p.totalLength :=
    Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (p.ordered i))
  have hmissing : ¬ Ioo (a+r) (b-r) ⊆ p.carrier := by
    intro h
    have hμ := (measure_mono (μ := volume) h).trans p.volume_le
    rw [Real.volume_Ioo] at hμ
    exact (not_le_of_gt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnonneg |>.2 hlen)) hμ
  obtain ⟨x, hx, hxout⟩ := Set.not_subset.mp hmissing
  refine ⟨x, by linarith [hx.1], by linarith [hx.2], Set.disjoint_left.mpr ?_⟩
  intro y hy hys
  have hwin : y ∈ Icc a b :=
    ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover ⟨hys, hwin⟩)
  apply hxout
  apply Set.mem_iUnion.mpr
  refine ⟨i, ?_⟩
  change c.lo i - r ≤ x ∧ x ≤ c.hi i + r
  exact ⟨by linarith [hi.1, hy.2], by linarith [hi.2, hy.1]⟩

end Maxwell.Cover
