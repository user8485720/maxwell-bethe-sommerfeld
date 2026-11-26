import Maxwell.BandBounds

/-! A finite cover of the admissible energies leaves an explicit closed gap.
There are n poles with n−1 surviving axes, and n−1 regular chambers with n axes. -/
namespace MaxwellND

open Set Maxwell

abbrev PoleLabels (n b : ℕ) := Fin n × (Fin (n-1) → Fin b)
abbrev RegularLabels (n b : ℕ) := Fin (n-1) × (Fin n → Fin b)
abbrev BandLabels (n b₁ b₂ : ℕ) := Sum (PoleLabels n b₁) (RegularLabels n b₂)

theorem card_bandLabels (n b₁ b₂ : ℕ) :
    Fintype.card (BandLabels n b₁ b₂) = n*b₁^(n-1) + (n-1)*b₂^n := by
  simp [BandLabels, PoleLabels, RegularLabels]

/-- Cover the actual candidate set by interval hulls, then choose a
positive-width compact interval disjoint from it. Empty label classes are allowed. -/
theorem interval_of_dimension_cover (n b₁ b₂ : ℕ)
    (pole : PoleLabels n b₁ → Set ℝ) (regular : RegularLabels n b₂ → Set ℝ)
    (target : Set ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (pd : ∀ i, ∀ x ∈ pole i, ∀ y ∈ pole i, |x-y| ≤ p)
    (rd : ∀ i, ∀ x ∈ regular i, ∀ y ∈ regular i, |x-y| ≤ q)
    (cover : target ∩ Icc 1 2 ⊆ (⋃ i, pole i) ∪ (⋃ i, regular i))
    (budget : (Fintype.card (PoleLabels n b₁) : ℝ)*p +
      (Fintype.card (RegularLabels n b₂) : ℝ)*q < 1/8) :
    let r : ℝ := 1/(4*((Fintype.card (BandLabels n b₁ b₂) : ℝ)+1))
    ∃ x, 0 < r ∧ 1 < x-r ∧ x+r < 2 ∧ Disjoint (Icc (x-r) (x+r)) target := by
  classical
  choose a b hab hlen hsub using fun i => Maxwell.compact_interval_for_band hp (pd i)
  choose a' b' hab' hlen' hsub' using fun i => Maxwell.compact_interval_for_band hq (rd i)
  let c : Maxwell.Cover.Family (BandLabels n b₁ b₂) :=
    ⟨Sum.elim a a', Sum.elim b b', fun i => by cases i <;> first | apply hab | apply hab'⟩
  have hc : target ∩ Icc 1 2 ⊆ c.carrier := by
    intro x hx
    rcases cover hx with h | h
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨Sum.inl i, hsub i hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨Sum.inr i, hsub' i hi⟩
  have total : c.totalLength < 1/8 := by
    unfold Maxwell.Cover.Family.totalLength
    rw [Fintype.sum_sum_type]
    have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlen i)
    have H' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlen' i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H H'
    exact (add_le_add H H').trans_lt budget
  let m : ℝ := Fintype.card (BandLabels n b₁ b₂)
  let r := 1/(4*(m+1))
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hr : 0 < r := by dsimp [r]; positivity
  have cost : 2*(m+1)*r = 1/2 := by
    have h : m+1 ≠ 0 := by linarith
    dsimp [r]
    field_simp
    ring
  have small : c.totalLength + 2*(m+1)*r < (2:ℝ)-1 := by rw [cost]; linarith
  obtain ⟨x, h₁, h₂, h₃⟩ := Maxwell.Cover.exists_closed_gap c hr small hc
  exact ⟨x, hr, h₁, h₂, h₃⟩

end MaxwellND
