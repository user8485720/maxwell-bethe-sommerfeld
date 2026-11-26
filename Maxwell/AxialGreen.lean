import Maxwell.Separation

/-! # Green's identity for the smooth axial operators -/

noncomputable section
namespace Maxwell.Separation.Smooth

open scoped ContDiff

private theorem face_conjugate_mul {T : ℝ} {ρ : Vector ℂ} {f g : A} {i : Axis}
    (hρ : star (ρ i) * ρ i = 1) (hf : FaceMultiplier T ρ f)
    (hg : FaceMultiplier T ρ g) (y : Fin 2 → ℝ) :
    (conjugate f * g).val (i.insertNth T y) = (conjugate f * g).val (i.insertNth 0 y) := by
  change star (f.val (i.insertNth T y)) * g.val (i.insertNth T y) =
    star (f.val (i.insertNth 0 y)) * g.val (i.insertNth 0 y)
  rw [hf i y, hg i y, star_mul]
  calc
    _ = (star (ρ i) * ρ i) * (star (f.val (i.insertNth 0 y)) * g.val (i.insertNth 0 y)) := by ring
    _ = _ := by rw [hρ, one_mul]

/-- Green's identity for a smooth axial operator with a real potential and
common unitary Bloch phases on the fields and their first axial derivatives. -/
theorem axialOperator_cellIntegral_symmetric {T : ℝ} (hT : 0 ≤ T) {ρ : Vector ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) (V : Vector A) (l : Vector ℝ) (t : ℝ)
    (i : Axis) (u v : A) (hV : ∀ x, star ((V i).val x) = (V i).val x)
    (hu : FaceMultiplier T ρ u) (hv : FaceMultiplier T ρ v)
    (hdu : FaceMultiplier T ρ (partialDer i u)) (hdv : FaceMultiplier T ρ (partialDer i v)) :
    cellIntegral T (conjugate (axialOperator calculus V l t i u) * v) =
      cellIntegral T (conjugate u * axialOperator calculus V l t i v) := by
  classical
  let flux : A := conjugate u * partialDer i v - conjugate (partialDer i u) * v
  let W : Vector A := fun j => if j = i then flux else 0
  have hface (j : Axis) (y : Fin 2 → ℝ) :
      (W j).val (j.insertNth T y) = (W j).val (j.insertNth 0 y) := by
    by_cases h : j = i
    · subst j
      rw [show W i = flux by simp [W]]
      change (conjugate u * partialDer i v).val (i.insertNth T y) -
          (conjugate (partialDer i u) * v).val (i.insertNth T y) =
        (conjugate u * partialDer i v).val (i.insertNth 0 y) -
          (conjugate (partialDer i u) * v).val (i.insertNth 0 y)
      rw [face_conjugate_mul (hρ i) hu hdv y, face_conjugate_mul (hρ i) hdu hv y]
    · simp [W, h]
  have hdiv : div calculus W = partialDer i flux := by
    change (∑ j, partialDer j (if j = i then flux else 0 : A)) = _
    simp only [apply_ite (partialDer _ : A → A), map_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have hz : cellIntegral T (partialDer i flux) = 0 := by
    have h := integral_div_zero T hT W hface
    rw [hdiv] at h
    exact h
  have hflux : partialDer i flux = conjugate u * partialDer i (partialDer i v) -
      conjugate (partialDer i (partialDer i u)) * v := by
    simp only [flux, map_sub, Derivation.leibniz, smul_eq_mul, partial_conjugate]
    ring
  have heq : conjugate (axialOperator calculus V l t i u) * v -
      conjugate u * axialOperator calculus V l t i v = partialDer i flux := by
    rw [hflux]
    apply Subtype.ext
    funext x
    change star (-((partialDer i (partialDer i u)).val x) -
        ((t - l i : ℝ) : ℂ) * (V i).val x * u.val x) * v.val x -
      star (u.val x) * (-((partialDer i (partialDer i v)).val x) -
        ((t - l i : ℝ) : ℂ) * (V i).val x * v.val x) =
      star (u.val x) * (partialDer i (partialDer i v)).val x -
        star ((partialDer i (partialDer i u)).val x) * v.val x
    have hr : star (((t - l i : ℝ) : ℂ)) = ((t - l i : ℝ) : ℂ) := Complex.conj_ofReal _
    simp only [star_sub, star_neg, star_mul, hr, hV]
    ring
  apply sub_eq_zero.mp
  rw [← map_sub, heq, hz]

end Maxwell.Separation.Smooth
