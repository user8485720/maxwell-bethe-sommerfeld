import Maxwell.BlochAxialSpace

/-! # Hidden symmetry on the smooth vector Bloch solution space -/

noncomputable section
namespace Maxwell.Separation.Smooth

open scoped InnerProductSpace

/-- Smooth vector fields with the prescribed multipliers solving the electric Maxwell equation. -/
def maxwellSolutionSpace (T : ℝ) (ρ : Vector ℂ) (B C : A) (l : Vector ℝ) :
    Submodule ℝ (Vector A) where
  carrier := {F | (∀ i, F i ∈ blochSpace T ρ) ∧ curlCurl calculus F = mulD B C l F}
  zero_mem' := by
    constructor
    · intro i
      exact (blochSpace T ρ).zero_mem
    · funext i
      simp [curlCurl_components, div, lap, mulD]
  add_mem' := by
    intro F G hF hG
    change (∀ i, (F + G) i ∈ blochSpace T ρ) ∧
      curlCurl calculus (F + G) = mulD B C l (F + G)
    refine ⟨fun i => (blochSpace T ρ).add_mem (hF.1 i) (hG.1 i), ?_⟩
    rw [curlCurl_add, hF.2, hG.2]
    funext i
    simp [mulD, mul_add]
  smul_mem' := by
    intro r F hF
    change (∀ i, (r • F) i ∈ blochSpace T ρ) ∧
      curlCurl calculus (r • F) = mulD B C l (r • F)
    refine ⟨fun i => (blochSpace T ρ).smul_mem r (hF.1 i), ?_⟩
    funext i
    have he : curlCurl calculus (r • F) i = r • curlCurl calculus F i := by
      simp only [curlCurl_components, div, lap, Pi.smul_apply, Derivation.map_smul,
        ← Finset.smul_sum, smul_sub]
    rw [he, hF.2]
    simp [mulD, Algebra.smul_def]
    ring

@[simp] theorem mem_maxwellSolutionSpace {T : ℝ} {ρ : Vector ℂ} {B C : A} {l : Vector ℝ}
    {F : Vector A} :
    F ∈ maxwellSolutionSpace T ρ B C l ↔
      (∀ i, F i ∈ blochSpace T ρ) ∧ curlCurl calculus F = mulD B C l F :=
  Iff.rfl

private theorem mul_mem_blochSpace {T : ℝ} {ρ : Vector ℂ} {b f : A}
    (hb : b ∈ blochSpace T 1) (hf : f ∈ blochSpace T ρ) : b * f ∈ blochSpace T ρ := by
  intro i x
  change b.val _ * f.val _ = ρ i * (b.val x * f.val x)
  rw [hb i x, hf i x]
  simp only [Pi.one_apply, one_mul]
  ring

private theorem inv_unit_mem_blochSpace {T : ℝ} {B : Aˣ}
    (hB : (↑B : A) ∈ blochSpace T 1) : (↑B⁻¹ : A) ∈ blochSpace T 1 := by
  intro i x
  have hm (y : X) : ((↑B⁻¹ : A).val y) * (↑B : A).val y = 1 :=
    congrArg (fun f : A => f.val y) B.inv_mul
  have hn : (↑B : A).val x ≠ 0 := by
    intro h
    simpa only [h, mul_zero, zero_ne_one] using hm x
  have hb : (↑B : A).val (x + T • dir i) = (↑B : A).val x := by
    simpa only [Pi.one_apply, one_mul] using hB i x
  simp only [Pi.one_apply, one_mul]
  apply mul_right_cancel₀ hn
  rw [← hb, hm]
  rw [hb, hm]

private theorem diag_mem_blochSpace {T : ℝ} {ρ : Vector ℂ} {F : Vector A}
    (hF : ∀ i, F i ∈ blochSpace T ρ) (l : Vector ℝ) (i : Axis) :
    diag l F i ∈ blochSpace T ρ := by
  simpa only [diag, ← Algebra.smul_def] using (blochSpace T ρ).smul_mem (l i) (hF i)

private theorem div_mem_blochSpace {T : ℝ} {ρ : Vector ℂ} {F : Vector A}
    (hF : ∀ i, F i ∈ blochSpace T ρ) : div calculus F ∈ blochSpace T ρ :=
  (blochSpace T ρ).sum_mem fun i _ => partialDer_mem_blochSpace (hF i) i

/-- The unique divergence potential obtained by division by the unit dielectric base. -/
def divergencePotential (B : Aˣ) (l : Vector ℝ) (F : Vector A) : A :=
  (↑B⁻¹ : A) * div calculus (diag l F)

theorem divergencePotential_mem {T : ℝ} {ρ : Vector ℂ} {B : Aˣ} {l : Vector ℝ}
    {F : Vector A} (hB : (↑B : A) ∈ blochSpace T 1) (hF : ∀ i, F i ∈ blochSpace T ρ) :
    divergencePotential B l F ∈ blochSpace T ρ :=
  mul_mem_blochSpace (inv_unit_mem_blochSpace hB)
    (div_mem_blochSpace (diag_mem_blochSpace hF l))

theorem divergencePotential_identities {B : Aˣ} {C : A} {l : Vector ℝ} {F : Vector A}
    (hax : ∀ i, calculus.partialD i (↑B : A) + c (l i) * calculus.partialD i C = 0)
    (hF : curlCurl calculus F = mulD (↑B : A) C l F) :
    div calculus F = -(C * divergencePotential B l F) ∧
      div calculus (diag l F) = (↑B : A) * divergencePotential B l F := by
  obtain ⟨f, hf, hLf⟩ := exists_divergence_potential calculus B.isUnit hax hF
  have he : divergencePotential B l F = f := by
    rw [divergencePotential, hLf, ← mul_assoc, Units.inv_mul, one_mul]
  rw [he]
  exact ⟨hf, hLf⟩

private def hiddenLinear (B : Aˣ) (l : Vector ℝ) : Vector A →ₗ[ℝ] Vector A where
  toFun F := diag l F + grad calculus (divergencePotential B l F)
  map_add' F G := by
    funext i
    simp only [Pi.add_apply, diag, grad, divergencePotential, div, mul_add, map_add,
      Finset.sum_add_distrib]
    abel
  map_smul' r F := by
    funext i
    have hdiag : diag l (r • F) = r • diag l F := by
      funext j
      simp only [diag, Pi.smul_apply, Algebra.smul_def]
      ac_rfl
    have hdiv : div calculus (r • diag l F) = r • div calculus (diag l F) := by
      simp only [div, Pi.smul_apply, Derivation.map_smul, Finset.smul_sum]
    have hpot : divergencePotential B l (r • F) = r • divergencePotential B l F := by
      rw [divergencePotential, hdiag, hdiv, divergencePotential]
      simp only [Algebra.smul_def]
      ac_rfl
    simp only [Pi.add_apply, hdiag, grad, hpot, Derivation.map_smul, RingHom.id_apply,
      Pi.smul_apply, smul_add]

/-- Hidden symmetry as an endomorphism of the actual smooth vector Maxwell solution space. -/
def hiddenSymmetryMap {T : ℝ} {ρ : Vector ℂ} (B : Aˣ) (C : A) (l : Vector ℝ)
    (hB : (↑B : A) ∈ blochSpace T 1)
    (hax : ∀ i, calculus.partialD i (↑B : A) + c (l i) * calculus.partialD i C = 0) :
    maxwellSolutionSpace T ρ (↑B : A) C l →ₗ[ℝ] maxwellSolutionSpace T ρ (↑B : A) C l :=
  ((hiddenLinear B l).comp (maxwellSolutionSpace T ρ (↑B : A) C l).subtype).codRestrict _
    fun F => by
      have hF := mem_maxwellSolutionSpace.mp F.property
      have hpot := divergencePotential_mem (l := l) hB hF.1
      obtain ⟨hdiv, hdivL⟩ := divergencePotential_identities hax hF.2
      refine mem_maxwellSolutionSpace.mpr ⟨fun i => ?_, hidden_symmetry calculus hax hF.2 hdiv hdivL⟩
      exact (blochSpace T ρ).add_mem (diag_mem_blochSpace hF.1 l i)
        (partialDer_mem_blochSpace hpot i)

@[simp] theorem hiddenSymmetryMap_val {T : ℝ} {ρ : Vector ℂ} (B : Aˣ) (C : A) (l : Vector ℝ)
    (hB : (↑B : A) ∈ blochSpace T 1)
    (hax : ∀ i, calculus.partialD i (↑B : A) + c (l i) * calculus.partialD i C = 0)
    (F : maxwellSolutionSpace T ρ (↑B : A) C l) :
    (hiddenSymmetryMap B C l hB hax F).val = diag l F.val + grad calculus (divergencePotential B l F.val) :=
  rfl

private theorem dielectric_mem_blochSpace_one {T : ℝ} {B C : A}
    (hB : B ∈ blochSpace T 1) (hC : C ∈ blochSpace T 1) (l : Vector ℝ) (i : Axis) :
    dielectric B C l i ∈ blochSpace T 1 :=
  (blochSpace T 1).add_mem hB ((blochSpace T 1).smul_mem (l i) hC)

/-- The differential endomorphism is the compression of the diagonal operator in
the physical weighted cell form. Bloch phases cancel in the boundary term. -/
theorem hiddenSymmetryMap_energy {T : ℝ} (hT : 0 ≤ T) {ρ : Vector ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) (B : Aˣ) (C : A) (l : Vector ℝ)
    (hB : (↑B : A) ∈ blochSpace T 1) (hC : C ∈ blochSpace T 1)
    (hax : ∀ i, calculus.partialD i (↑B : A) + c (l i) * calculus.partialD i C = 0)
    (F G : maxwellSolutionSpace T ρ (↑B : A) C l) :
    (∑ i, energyForm T (dielectric (↑B : A) C l) i (hiddenSymmetryMap B C l hB hax F).val G.val) =
      ∑ i, l i * energyForm T (dielectric (↑B : A) C l) i F.val G.val := by
  have hF := mem_maxwellSolutionSpace.mp F.property
  have hG := mem_maxwellSolutionSpace.mp G.property
  simp only [hiddenSymmetryMap_val]
  exact energyForm_compression hT hρ l (dielectric (↑B : A) C l) F.val G.val
    (divergencePotential B l F.val)
    (faceMultiplier_of_mem_blochSpace (divergencePotential_mem hB hF.1))
    (fun i => faceMultiplier_of_mem_blochSpace
      (mul_mem_blochSpace (dielectric_mem_blochSpace_one hB hC l i) (hG.1 i)))
    (div_dielectric_zero calculus hG.2)

/-- Symmetry in the real weighted cell form on smooth Maxwell fields. -/
theorem hiddenSymmetryMap_symmetric {T : ℝ} (hT : 0 ≤ T) {ρ : Vector ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) (B : Aˣ) (C : A) (l : Vector ℝ)
    (hB : (↑B : A) ∈ blochSpace T 1) (hC : C ∈ blochSpace T 1)
    (hax : ∀ i, calculus.partialD i (↑B : A) + c (l i) * calculus.partialD i C = 0)
    (hreal : ∀ i x, star ((dielectric (↑B : A) C l i).val x) =
      (dielectric (↑B : A) C l i).val x)
    (F G : maxwellSolutionSpace T ρ (↑B : A) C l) :
    (∑ i, energyForm T (dielectric (↑B : A) C l) i (hiddenSymmetryMap B C l hB hax F).val G.val) =
      ∑ i, energyForm T (dielectric (↑B : A) C l) i F.val (hiddenSymmetryMap B C l hB hax G).val := by
  rw [hiddenSymmetryMap_energy hT hρ B C l hB hC hax]
  calc
    _ = ∑ i, l i * energyForm T (dielectric (↑B : A) C l) i G.val F.val := by
      exact Finset.sum_congr rfl fun i _ => congrArg ((l i) * ·) (energyForm_symmetric _ hreal i F.val G.val)
    _ = ∑ i, energyForm T (dielectric (↑B : A) C l) i (hiddenSymmetryMap B C l hB hax G).val F.val :=
      (hiddenSymmetryMap_energy hT hρ B C l hB hC hax G F).symm
    _ = _ := Finset.sum_congr rfl fun i _ => energyForm_symmetric _ hreal i _ _

private theorem compression_eigenpair_of_embedding
    {U H : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [Nontrivial U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : U →ₗ[ℝ] H) (hJ : Function.Injective J)
    (S : U →ₗ[ℝ] U) (l : Vector ℝ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1)
    (Q : Axis → U → U → ℝ) (hsym : ∀ i f g, Q i f g = Q i g f)
    (hpos : ∀ i f, 0 ≤ Q i f f)
    (hinner : ∀ f g, ⟪J f, J g⟫_ℝ = ∑ i, Q i f g)
    (hS : ∀ f g, ∑ i, Q i (S f) g = ∑ i, l i * Q i f g) :
    ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ ∃ F : U, F ≠ 0 ∧ S F = t • F := by
  let K := LinearMap.range J
  let e : U ≃ₗ[ℝ] K := LinearEquiv.ofInjective J hJ
  letI : FiniteDimensional ℝ K := LinearMap.finiteDimensional_range J
  letI : Nontrivial K := e.injective.nontrivial
  let SK : K →ₗ[ℝ] K := e.toLinearMap.comp (S.comp e.symm.toLinearMap)
  let QK : Axis → K → K → ℝ := fun i f g => Q i (e.symm f) (e.symm g)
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

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 2400000 in
/-- A nonzero finite-dimensional smooth solution space, realized by its physical
weighted cell inner product, contains a hidden-symmetry eigenfield. -/
theorem hidden_symmetry_eigenpair {T : ℝ} (hT : 0 ≤ T) {ρ : Vector ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) (B : Aˣ) (C : A) (l : Vector ℝ)
    (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1)
    (hB : (↑B : A) ∈ blochSpace T 1) (hC : C ∈ blochSpace T 1)
    (hax : ∀ i, calculus.partialD i (↑B : A) + c (l i) * calculus.partialD i C = 0)
    (hreal : ∀ i x, star ((dielectric (↑B : A) C l i).val x) =
      (dielectric (↑B : A) C l i).val x)
    (hpos : ∀ i x, 0 ≤ ((dielectric (↑B : A) C l i).val x).re)
    [hFinite : FiniteDimensional ℝ (maxwellSolutionSpace T ρ (↑B : A) C l)]
    [hNontrivial : Nontrivial (maxwellSolutionSpace T ρ (↑B : A) C l)]
    {H : Type*} [hNorm : NormedAddCommGroup H] [hInner : InnerProductSpace ℝ H]
    (J : maxwellSolutionSpace T ρ (↑B : A) C l →ₗ[ℝ] H) (hJ : Function.Injective J)
    (hinner : ∀ F G, ⟪J F,J G⟫_ℝ = ∑ i, energyForm T (dielectric (↑B : A) C l) i F.val G.val) :
    ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ ∃ F : Vector A,
      F ≠ 0 ∧ (∀ i, F i ∈ blochSpace T ρ) ∧ curlCurl calculus F = mulD (↑B : A) C l F ∧
      ∃ f : A, f = divergencePotential B l F ∧ f ∈ blochSpace T ρ ∧
        div calculus F = -(C * f) ∧ div calculus (diag l F) = (↑B : A) * f ∧
        diag l F + grad calculus f = t • F ∧ EigenComponents calculus l t F f := by
  let S := hiddenSymmetryMap (ρ := ρ) B C l hB hax
  let Q : Axis → maxwellSolutionSpace T ρ (↑B : A) C l →
      maxwellSolutionSpace T ρ (↑B : A) C l → ℝ :=
    fun i F G => energyForm T (dielectric (↑B : A) C l) i F.val G.val
  have hQsym (i : Axis) (F G : maxwellSolutionSpace T ρ (↑B : A) C l) : Q i F G = Q i G F :=
    energyForm_symmetric _ hreal i F.val G.val
  have hQpos (i : Axis) (F : maxwellSolutionSpace T ρ (↑B : A) C l) : 0 ≤ Q i F F :=
    energyForm_nonneg _ hpos i F.val
  have hE (F G : maxwellSolutionSpace T ρ (↑B : A) C l) :
      (∑ i, Q i (S F) G) = ∑ i, l i * Q i F G :=
    hiddenSymmetryMap_energy hT hρ B C l hB hC hax F G
  obtain ⟨t, ht₁, ht₂, F, hFne, hEig⟩ :=
    @compression_eigenpair_of_embedding (maxwellSolutionSpace T ρ (↑B : A) C l) H
      _ _ hFinite hNontrivial hNorm hInner J hJ S l hl Q hQsym hQpos hinner hE
  let f := divergencePotential B l F.val
  have hphys : diag l F.val + grad calculus f = t • F.val := by
    change (S F).val = (t • F).val
    exact congrArg (fun Y : maxwellSolutionSpace T ρ (↑B : A) C l => Y.val) hEig
  have hmem := mem_maxwellSolutionSpace.mp F.property
  obtain ⟨hdiv, hdivL⟩ := divergencePotential_identities hax hmem.2
  have hFn : F.val ≠ 0 := fun hz => hFne (Subtype.ext hz)
  exact ⟨t, ht₁, ht₂, F.val, hFn, hmem.1, hmem.2, f, rfl, divergencePotential_mem hB hmem.1,
    hdiv, hdivL, hphys, eigen_components calculus hphys⟩

end Maxwell.Separation.Smooth
