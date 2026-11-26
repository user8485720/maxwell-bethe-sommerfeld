import MaxwellND.BlochSeparation

/-! Physical weighted compression of the smooth electric Maxwell operator. -/

noncomputable section
namespace MaxwellND.Smooth

open scoped InnerProductSpace
variable {n : ℕ}

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1000000

/-- The differential endomorphism is the compression of the diagonal operator in
the physical weighted cell form. Bloch phases cancel in the boundary term. -/
theorem hiddenSymmetryMap_energy {T : ℝ} (hT : 0 ≤ T) {ρ : Vector (n + 1) ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) (B : (A (n + 1))ˣ) (C : (A (n + 1))) (l : Vector (n + 1) ℝ)
    (hB : (↑B : (A (n + 1))) ∈ blochSpace T 1) (hC : C ∈ blochSpace T 1)
    (hax : ∀ i, (calculus (n + 1)).partialD i (↑B : (A (n + 1))) + c (l i) * (calculus (n + 1)).partialD i C = 0)
    (F G : maxwellSolutionSpace T ρ (↑B : (A (n + 1))) C l) :
    (∑ i, energyForm T (dielectric (↑B : (A (n + 1))) C l) i (hiddenSymmetryMap B C l hB hax F).val G.val) =
      ∑ i, l i * energyForm T (dielectric (↑B : (A (n + 1))) C l) i F.val G.val := by
  have hF := mem_maxwellSolutionSpace.mp F.property
  have hG := mem_maxwellSolutionSpace.mp G.property
  simp only [hiddenSymmetryMap_val]
  exact energyForm_compression hT hρ l (dielectric (↑B : (A (n + 1))) C l) F.val G.val
    (divergencePotential B l F.val)
    (faceMultiplier_of_mem_blochSpace (divergencePotential_mem hB hF.1))
    (fun i => faceMultiplier_of_mem_blochSpace
      (mul_mem_blochSpace (dielectric_mem_blochSpace_one hB hC l i) (hG.1 i)))
    (div_dielectric_zero (calculus (n + 1)) hG.2)

private theorem compression_eigenpair_of_embedding
    {U H : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [Nontrivial U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : U →ₗ[ℝ] H) (hJ : Function.Injective J)
    (S : U →ₗ[ℝ] U) (l : Vector (n + 1) ℝ) {a b : ℝ} (hl : ∀ i, a ≤ l i ∧ l i ≤ b)
    (Q : Fin (n + 1) → U → U → ℝ) (hsym : ∀ i f g, Q i f g = Q i g f)
    (hpos : ∀ i f, 0 ≤ Q i f f)
    (hinner : ∀ f g, ⟪J f, J g⟫_ℝ = ∑ i, Q i f g)
    (hS : ∀ f g, ∑ i, Q i (S f) g = ∑ i, l i * Q i f g) :
    ∃ t : ℝ, a ≤ t ∧ t ≤ b ∧ ∃ F : U, F ≠ 0 ∧ S F = t • F := by
  let K := LinearMap.range J
  let e : U ≃ₗ[ℝ] K := LinearEquiv.ofInjective J hJ
  letI : FiniteDimensional ℝ K := LinearMap.finiteDimensional_range J
  letI : Nontrivial K := e.injective.nontrivial
  let SK : K →ₗ[ℝ] K := e.toLinearMap.comp (S.comp e.symm.toLinearMap)
  let QK : Fin (n + 1) → K → K → ℝ := fun i f g => Q i (e.symm f) (e.symm g)
  have he (f : K) : J (e.symm f) = f.val :=
    congrArg Subtype.val (e.apply_symm_apply f)
  have hid (f g : K) : ⟪f,g⟫_ℝ = ∑ i, QK i f g := by
    change ⟪f.val,g.val⟫_ℝ = _
    rw [← he f, ← he g]
    exact hinner (e.symm f) (e.symm g)
  have hSK (f g : K) : ⟪SK f,g⟫_ℝ = ∑ i, l i * QK i f g := by
    rw [hid]
    change (∑ i, Q i (e.symm (e (S (e.symm f)))) (e.symm g)) = _
    simp only [LinearEquiv.symm_apply_apply, QK]
    exact hS (e.symm f) (e.symm g)
  obtain ⟨t, ht₁, ht₂, f, hfne, hfe⟩ := compression_eigenpair SK l hl QK
    (fun i f g => hsym i (e.symm f) (e.symm g)) (fun i f => hpos i (e.symm f)) hid hSK
  refine ⟨t, ht₁, ht₂, e.symm f, ?_, ?_⟩
  · intro h
    apply hfne
    simpa only [LinearEquiv.apply_symm_apply, map_zero] using congrArg e h
  · have h := congrArg e.symm hfe
    change e.symm (e (S (e.symm f))) = e.symm (t • f) at h
    simpa only [LinearEquiv.symm_apply_apply, map_smul] using h

/-- A nonzero finite-dimensional smooth solution space, realized by its physical
weighted cell inner product, contains a hidden-symmetry eigenfield. -/
theorem hidden_symmetry_eigenpair {T : ℝ} (hT : 0 < T) {ρ : Vector (n + 1) ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) (B : (A (n + 1))ˣ) (C : (A (n + 1))) (l : Vector (n + 1) ℝ)
    {a b : ℝ} (hl : ∀ i, a ≤ l i ∧ l i ≤ b)
    (hB : (↑B : (A (n + 1))) ∈ blochSpace T 1) (hC : C ∈ blochSpace T 1)
    (hax : ∀ i, (calculus (n + 1)).partialD i (↑B : (A (n + 1))) + c (l i) * (calculus (n + 1)).partialD i C = 0)
    (hreal : ∀ i x, star ((dielectric (↑B : (A (n + 1))) C l i).val x) =
      (dielectric (↑B : (A (n + 1))) C l i).val x)
    (hpos : ∀ i x, 0 < ((dielectric (↑B : (A (n + 1))) C l i).val x).re)
    [hFinite : FiniteDimensional ℝ (maxwellSolutionSpace T ρ (↑B : (A (n + 1))) C l)]
    [hNontrivial : Nontrivial (maxwellSolutionSpace T ρ (↑B : (A (n + 1))) C l)]
    :
    ∃ t : ℝ, a ≤ t ∧ t ≤ b ∧ ∃ F : Vector (n + 1) (A (n + 1)),
      F ≠ 0 ∧ (∀ i, F i ∈ blochSpace T ρ) ∧ electricOperator (calculus (n + 1)) F = mulD (↑B : (A (n + 1))) C l F ∧
      ∃ f : (A (n + 1)), f = divergencePotential B l F ∧ f ∈ blochSpace T ρ ∧
        div (calculus (n + 1)) F = -(C * f) ∧ div (calculus (n + 1)) (diag l F) = (↑B : (A (n + 1))) * f ∧
        diag l F + grad (calculus (n + 1)) f = t • F ∧ EigenComponents (calculus (n + 1)) l t F f := by
  let S := hiddenSymmetryMap (ρ := ρ) B C l hB hax
  let Q : Fin (n + 1) → maxwellSolutionSpace T ρ (↑B : (A (n + 1))) C l →
      maxwellSolutionSpace T ρ (↑B : (A (n + 1))) C l → ℝ :=
    fun i F G => energyForm T (dielectric (↑B : (A (n + 1))) C l) i F.val G.val
  have hQsym (i : Fin (n + 1)) (F G : maxwellSolutionSpace T ρ (↑B : (A (n + 1))) C l) : Q i F G = Q i G F :=
    energyForm_symmetric _ hreal i F.val G.val
  have hQpos (i : Fin (n + 1)) (F : maxwellSolutionSpace T ρ (↑B : (A (n + 1))) C l) : 0 ≤ Q i F F :=
    energyForm_nonneg _ (fun i x => (hpos i x).le) i F.val
  have hE (F G : maxwellSolutionSpace T ρ (↑B : (A (n + 1))) C l) :
      (∑ i, Q i (S F) G) = ∑ i, l i * Q i F G :=
    hiddenSymmetryMap_energy hT.le hρ B C l hB hC hax F G
  obtain ⟨J, hJ, hinner⟩ := exists_weightedCellEmbedding hT hρ
    (dielectric (↑B : (A (n + 1))) C l) hreal hpos (dielectric_mem_blochSpace_one hB hC l)
    (maxwellSolutionSpace T ρ (↑B : (A (n + 1))) C l)
    (fun F hF => (mem_maxwellSolutionSpace.mp hF).1)
  obtain ⟨t, ht₁, ht₂, F, hFne, hEig⟩ :=
    @compression_eigenpair_of_embedding n
      (maxwellSolutionSpace T ρ (↑B : A (n + 1)) C l)
      (PiLp 2 (fun _ : Fin (n + 1) => PhysicalCellL2 (n + 1) T))
      _ _ hFinite hNontrivial _ _ J hJ S l a b hl Q hQsym hQpos hinner hE
  let f := divergencePotential B l F.val
  have hphys : diag l F.val + grad (calculus (n + 1)) f = t • F.val := by
    change (S F).val = (t • F).val
    exact congrArg (fun Y : maxwellSolutionSpace T ρ (↑B : (A (n + 1))) C l => Y.val) hEig
  have hmem := mem_maxwellSolutionSpace.mp F.property
  obtain ⟨hdiv, hdivL⟩ := divergencePotential_identities hax hmem.2
  have hFn : F.val ≠ 0 := fun hz => hFne (Subtype.ext hz)
  exact ⟨t, ht₁, ht₂, F.val, hFn, hmem.1, hmem.2, f, rfl, divergencePotential_mem hB hmem.1,
    hdiv, hdivL, hphys, eigen_components (calculus (n + 1)) hphys⟩

end MaxwellND.Smooth
