import Maxwell.BandBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Ordered Rayleigh values of complex trial spaces

The form domain carries its physical normalization norm. A form may be unbounded
on the full unit sphere. Upper bounds are required on each finite-dimensional
plane, and a common lower bound suffices for the outer infimum.
-/

namespace Maxwell.MinMax

open Set Metric Module

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- One trial subspace of dimension exactly `k+1`. The basis witness is a
proposition, so each geometric subspace occurs once. The indexing starts at zero. -/
structure Plane (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] (k : ℕ) where
  space : Submodule ℂ H
  hasBasis : Nonempty (Basis (Fin (k+1)) ℂ space)

variable {k j : ℕ}

theorem Plane.finrank (P : Plane H k) : Module.finrank ℂ P.space = k+1 := by
  simpa using Module.finrank_eq_card_basis P.hasBasis.some

instance (P : Plane H k) : FiniteDimensional ℂ P.space :=
  P.hasBasis.some.finiteDimensional_of_finite

/-- The normalized trial vectors in a plane, with the ambient space's norm. -/
abbrev Plane.Ray (P : Plane H k) := sphere (0 : P.space) 1

instance (P : Plane H k) : Nonempty P.Ray := by
  letI : Nontrivial P.space := Module.finrank_pos_iff.mp (by rw [P.finrank]; omega)
  exact NormedSpace.sphere_nonempty_rclike ℂ zero_le_one

def Plane.vector (P : Plane H k) (u : P.Ray) : H := u.val.val

@[simp] theorem Plane.vector_norm (P : Plane H k) (u : P.Ray) : ‖P.vector u‖ = 1 := by
  change ‖(u.val : P.space)‖ = 1
  exact mem_sphere_zero_iff_norm.mp u.property

/-- Largest normalized Rayleigh value on a given plane. -/
def Plane.top (P : Plane H k) (q : H → ℝ) : ℝ := ⨆ u : P.Ray, q (P.vector u)

/-- The ordered variational value over all planes of dimension `k+1`. -/
def level (k : ℕ) (q : H → ℝ) : ℝ := ⨅ P : Plane H k, P.top q

/-- The finite real-valued min–max operations have their usual interpretation
under these local upper bounds and global semiboundedness. -/
structure Admissible (k : ℕ) (q : H → ℝ) : Prop where
  above : ∀ P : Plane H k, BddAbove (Set.range fun u : P.Ray ↦ q (P.vector u))
  lower : ∃ l : ℝ, ∀ x : H, ‖x‖ = 1 → l ≤ q x

theorem Admissible.outer_bddBelow {q : H → ℝ} (h : Admissible k q) :
    BddBelow (Set.range fun P : Plane H k ↦ P.top q) := by
  obtain ⟨l, hl⟩ := h.lower
  refine ⟨l, ?_⟩
  rintro _ ⟨P, rfl⟩
  let u : P.Ray := Classical.choice inferInstance
  exact (hl _ (P.vector_norm u)).trans (le_ciSup (h.above P) u)

/-- Continuity restricted to each plane gives the required individual upper
bounds by compactness of the finite-dimensional unit sphere. -/
theorem admissible_of_continuousOn_planes (q : H → ℝ)
    (hl : ∃ l : ℝ, ∀ x : H, ‖x‖ = 1 → l ≤ q x)
    (hc : ∀ P : Plane H k, Continuous fun x : P.space ↦ q x.val) : Admissible k q := by
  refine ⟨fun P ↦ ?_, hl⟩
  haveI : ProperSpace P.space := FiniteDimensional.proper ℂ P.space
  have hcomp := (isCompact_sphere (0 : P.space) 1).image (hc P)
  have hrange : (Set.range fun u : P.Ray ↦ q (P.vector u)) =
      (fun x : P.space ↦ q x.val) '' sphere (0 : P.space) 1 := by
    ext y
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u.val, u.property, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩
  rw [hrange]
  exact hcomp.bddAbove

theorem level_mono [Nonempty (Plane H k)] {q q' : H → ℝ}
    (h : Admissible k q) (h' : Admissible k q')
    (hle : ∀ x, ‖x‖ = 1 → q x ≤ q' x) : level k q ≤ level k q' := by
  apply ciInf_mono h.outer_bddBelow
  intro P
  exact ciSup_mono (h'.above P) fun u ↦ hle _ (P.vector_norm u)

private theorem level_map [Nonempty (Plane H k)] {q : H → ℝ} (h : Admissible k q)
    (e : ℝ ≃o ℝ) : level k (fun x ↦ e (q x)) = e (level k q) := by
  unfold level
  rw [e.map_ciInf h.outer_bddBelow]
  apply iInf_congr
  intro P
  exact (e.map_ciSup (h.above P)).symm

theorem level_add [Nonempty (Plane H k)] {q : H → ℝ} (h : Admissible k q) (c : ℝ) :
    level k (fun x ↦ q x+c) = level k q+c := level_map h (OrderIso.addRight c)

theorem level_smul [Nonempty (Plane H k)] {q : H → ℝ} (h : Admissible k q)
    {c : ℝ} (hc : 0 < c) : level k (fun x ↦ c*q x) = c*level k q :=
  level_map h (OrderIso.mulLeft₀ c hc)

/-- Positively scaled and shifted normalized Rayleigh forms remain admissible. -/
theorem Admissible.affine {q : H → ℝ} (h : Admissible k q) {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    Admissible k (fun x ↦ a*q x+c) := by
  constructor
  · intro P
    obtain ⟨B,hB⟩ := h.above P
    refine ⟨a*B+c, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hB (Set.mem_range_self u)) ha) c
  · obtain ⟨B,hB⟩ := h.lower
    exact ⟨a*B+c, fun x hx ↦ add_le_add_left (mul_le_mul_of_nonneg_left (hB x hx) ha) c⟩

/-- A uniform error on normalized vectors preserves local boundedness and
global semiboundedness even when the original kinetic form is unbounded. -/
theorem Admissible.of_perturbation {q q' : H → ℝ} (h : Admissible k q) {r : ℝ}
    (hd : ∀ x, ‖x‖ = 1 → |q' x-q x| ≤ r) : Admissible k q' := by
  constructor
  · intro P
    obtain ⟨B, hB⟩ := h.above P
    refine ⟨B+r, ?_⟩
    rintro _ ⟨u, rfl⟩
    have h₁ : q (P.vector u) ≤ B := hB (Set.mem_range_self u)
    linarith [(abs_le.mp (hd _ (P.vector_norm u))).2]
  · obtain ⟨B,hB⟩ := h.lower
    exact ⟨B-r, fun x hx ↦ by linarith [(abs_le.mp (hd x hx)).1, hB x hx]⟩

/-- Additive Rayleigh perturbation bound for the actual infimum of plane suprema. -/
theorem level_perturbation [Nonempty (Plane H k)] {q q' : H → ℝ}
    (h : Admissible k q) {r : ℝ} (hd : ∀ x, ‖x‖ = 1 → |q' x-q x| ≤ r) :
    |level k q' - level k q| ≤ r := by
  have h' := h.of_perturbation hd
  have hplus (f : H → ℝ) (hf : Admissible k f) : Admissible k (fun x ↦ f x+r) := by
    simpa only [one_mul] using hf.affine (a := 1) (by norm_num) r
  have h₁ := level_mono h' (hplus q h) (fun x hx ↦ by linarith [(abs_le.mp (hd x hx)).2])
  have h₂ := level_mono h (hplus q' h') (fun x hx ↦ by linarith [(abs_le.mp (hd x hx)).1])
  rw [level_add h r] at h₁
  rw [level_add h' r] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end Maxwell.MinMax
