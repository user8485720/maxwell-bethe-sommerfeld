import Maxwell.JointLevels
import Maxwell.BlochCharacter

/-! # The restricted axial operators with the physical cell inner product -/
noncomputable section
namespace Maxwell.Separation.Smooth

open scoped InnerProductSpace Function ContDiff

/-- The smooth scalar total-energy eigenspace at physical Bloch momentum k. -/
abbrev blochEnergySpace (P : ℝ) (k : X) (V : Vector A) (l : Vector ℝ) (t b : ℝ) :=
  axialEnergySpace calculus V l t b (blochSpace P (coordinateCharacter P k))

/-- On the smooth total-energy subspace the three coordinate operators preserve the
physical cell form. A finite-dimensional embedding with that form gives the Hill levels
of any nonzero solution, simultaneously for every linear constraint on that solution. -/
theorem hill_levels_of_cell_inner {P t b : ℝ} (hP : 0 < P) (k l : X) (V : Vector A)
    (haxial : Axial calculus V) (v : Axis → ℝ → ℝ) (hv : ∀ i, Continuous (v i))
    (hp : ∀ i, Function.Periodic (v i) P) (hV : ∀ i x, (V i).val x = (v i (x i) : ℂ))
    [FiniteDimensional ℝ (blochEnergySpace P k V l t b)]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : blochEnergySpace P k V l t b →ₗ[ℝ] H) (hinj : Function.Injective M)
    (hinner : ∀ f g, inner ℝ (M f) (M g) = (cellIntegral P (conjugate f.val * g.val)).re)
    (f : blochEnergySpace P k V l t b) (hf : f.val ≠ 0) :
    ∃ μ : Axis → ℝ,
      (∀ i, Hill.discriminant (q := fun s => -(t - l i) * v i s - μ i)
        (by fun_prop (disch := exact hv _)) hP (fun s => by simp only [hp i s]) =
        2 * Real.cos (P * k i)) ∧
      ∀ (w : Axis → ℝ) (a : ℝ),
        (∑ i, w i • axialOperator calculus V l t i f.val) = a • f.val → (∑ i, w i * μ i) = a := by
  classical
  let U := blochSpace P (coordinateCharacter P k)
  let S := axialEnergySpace calculus V l t b U
  let e : S ≃ₗ[ℝ] M.range := LinearEquiv.ofInjective M hinj
  let J : M.range →ₗ[ℝ] A := S.subtype.comp e.symm.toLinearMap
  have hU (i : Axis) (g : A) (hg : g ∈ U) : axialMap calculus V l t i g ∈ U :=
    axialMap_mem_blochSpace V l t (fun j s => (v j s : ℂ))
      (fun j s => congrArg Complex.ofReal (hp j s)) hV hg i
  let D (i : Axis) : S →ₗ[ℝ] S := (axialMap calculus V l t i).restrict fun _ hg =>
    axialMap_mem_energySpace calculus V haxial l t b U hU hg i
  let T (i : Axis) : M.range →ₗ[ℝ] M.range := e.toLinearMap.comp ((D i).comp e.symm.toLinearMap)
  have hT (i : Axis) (x : S) : T i (e x) = e (D i x) := by simp [T]
  have hJ (x : S) : J (e x) = x.val := by simp [J]
  have hid (x y : S) : inner ℝ (e x) (e y) = (cellIntegral P (conjugate x.val * y.val)).re :=
    hinner x y
  have hs (i : Axis) : (T i).IsSymmetric := by
    intro x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [hT, hT, hid, hid]
    exact congrArg Complex.re (axialMap_symmetric_on_blochSpace hP.le (coordinateCharacter_unit P k)
      V l t i (fun x => by rw [hV]; exact Complex.conj_ofReal _) x.property.1 y.property.1)
  have hc : Pairwise (Commute on T) := by
    intro i j _
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    change T i (T j (e x)) = T j (T i (e x))
    rw [hT, hT, hT, hT]
    apply congrArg e
    apply Subtype.ext
    exact DFunLike.congr_fun (axialMap_commute calculus V haxial l t i j).eq x.val
  letI : FiniteDimensional ℝ M.range := FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  have hg : e f ≠ 0 := fun h => hf (congrArg Subtype.val (e.injective (h.trans e.map_zero.symm)))
  obtain ⟨μ,hμ,hw⟩ := exists_hill_levels_of_realization T hs hc J
    (Subtype.val_injective.comp e.symm.injective) hP (fun i => P * k i) l V v hv hp hV
    (fun x i y => by
      obtain ⟨x,rfl⟩ := e.surjective x
      rw [hJ, ← coordinateCharacter_eq]
      exact x.property.1 i y)
    (fun x i => by
      obtain ⟨x,rfl⟩ := e.surjective x
      rw [hT, hJ, hJ]
      rfl) hg
  exact ⟨μ,hμ,by simpa only [hJ] using hw⟩

end Maxwell.Separation.Smooth
