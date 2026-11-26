import Maxwell.ScalarAdmission
import Maxwell.WeightedBloch
import Maxwell.SmoothElectric
import Maxwell.HiddenSymmetry

/-! # Separation of both polarizations of a smooth electric Bloch mode -/
noncomputable section
namespace Maxwell.Separation.Smooth
open scoped BoundedContinuousFunction ContDiff

/-- A nonzero classical three-dimensional Bloch solution for the separated diagonal
dielectric forces a Hill tuple in a regular chamber or at a pole. Both boundary
conditions, the finite-dimensional eigenspaces and their physical inner products are
realized within the theorem. -/
theorem separated_hill_admission_of_smooth_mode {P z m : ℝ} (hP : 0 < P) (k : X)
    (hz : 0 < z) (hm : 0 < m) (b : Axis → X →ᵇ ℝ)
    (hb : ∀ i, Bloch.Periodic P (fun x => (b i x : ℂ))) (hlower : ∀ i x, m ≤ b i x)
    (V : Vector A) (v : Axis → ℝ → ℝ) (hv : ∀ i, Continuous (v i))
    (hp : ∀ i, Function.Periodic (v i) P) (hV : ∀ i x, (V i).val x = (v i (x i) : ℂ))
    (ha : Axial calculus V) (Bnd : Axis → ℝ) (hBnd : ∀ i x, ‖(V i).val x‖ ≤ Bnd i)
    (hD : ∀ i x, (dielectric (base z principalAxes V) (potentialSum V) principalAxes i).val x =
      (z : ℂ) * (b i x : ℂ))
    (F₀ : Vector A) (hF₀ : F₀ ≠ 0) (hphase : ∀ i, F₀ i ∈ blochSpace P (coordinateCharacter P k))
    (heq : curlCurl calculus F₀ = mulD (base z principalAxes V) (potentialSum V) principalAxes F₀) :
    ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ SeparatedHillAdmission hP k principalAxes t z v hv hp := by
  classical
  let C := potentialSum V
  have hreal (i : Axis) (x : X) : star ((dielectric (base z principalAxes V) C principalAxes i).val x) =
      (dielectric (base z principalAxes V) C principalAxes i).val x := by
    rw [hD]; simp
  have hdpos (i : Axis) (x : X) : 0 < ((dielectric (base z principalAxes V) C principalAxes i).val x).re := by
    rw [hD, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos hz (hm.trans_le (hlower i x))
  have hu : IsUnit (base z principalAxes V) := by
    apply unit_of_nonzero
    intro x he
    have h := hdpos 1 x
    have hs : (dielectric (base z principalAxes V) C principalAxes 1) = base z principalAxes V := by
      simp [dielectric, show principalAxes 1 = 0 from rfl, c]
    rw [hs, he, Complex.zero_re] at h
    exact (lt_irrefl 0) h
  let u : Aˣ := hu.unit
  have huval : (↑u : A) = base z principalAxes V := hu.unit_spec
  let U := blochSpace P (1 : Vector ℂ)
  have hVp (i : Axis) : V i ∈ U := by
    intro j x
    simp only [hV, Pi.one_apply, one_mul]
    by_cases he : i = j
    · subst j
      simp [dir, hp i (x i)]
    · simp [dir, Ne.symm he]
  have hC : C ∈ U := U.sum_mem fun i _ => hVp i
  have hBase : (↑u : A) ∈ U := by
    rw [huval]
    apply U.sub_mem
    · intro i x
      simp [c]
    · exact U.sum_mem fun i _ => (show principalAxes i • V i ∈ U from U.smul_mem _ (hVp i))
  have hwt (i : Axis) : dielectric (↑u : A) C principalAxes i ∈ U :=
    U.add_mem hBase (show principalAxes i • C ∈ U from U.smul_mem _ hC)
  let S := maxwellSolutionSpace P (coordinateCharacter P k) (↑u : A) C principalAxes
  have hS (F : Vector A) (hF : F ∈ S) := (mem_maxwellSolutionSpace.mp hF).1
  have hEq (F : Vector A) (hF : F ∈ S) := (mem_maxwellSolutionSpace.mp hF).2
  have hD' : ∀ i x, (dielectric (↑u : A) C principalAxes i).val x = (z : ℂ) * (b i x : ℂ) := by
    simpa only [huval] using hD
  letI : FiniteDimensional ℝ S := finiteDimensional_smoothElectric hP k b hb hm hlower hz hD' S hS hEq
  have hFmem : F₀ ∈ S := mem_maxwellSolutionSpace.mpr ⟨hphase, by simpa only [huval] using heq⟩
  letI : Nontrivial S := ⟨⟨⟨F₀, hFmem⟩, 0, fun h => hF₀ (congrArg Subtype.val h)⟩⟩
  have hr : ∀ i x, star ((dielectric (↑u : A) C principalAxes i).val x) =
      (dielectric (↑u : A) C principalAxes i).val x := by simpa only [huval] using hreal
  have hpos : ∀ i x, 0 < ((dielectric (↑u : A) C principalAxes i).val x).re := by
    simpa only [huval] using hdpos
  obtain ⟨J,hJ,hinner⟩ := exists_weightedCellEmbedding hP (coordinateCharacter_unit P k)
    (dielectric (↑u : A) C principalAxes) hr hpos hwt S hS
  have hl (i : Axis) : -1 ≤ principalAxes i ∧ principalAxes i ≤ 1 := by
    fin_cases i <;> norm_num [principalAxes]
  have hax (i : Axis) : calculus.partialD i (↑u : A) + c (principalAxes i) * calculus.partialD i C = 0 := by
    rw [huval]; exact axial_derivative calculus principalAxes z V ha i
  obtain ⟨t,ht₁,ht₂,F,hF,hFp,hM,f,_,hfp,hd,hdL,_,hEig⟩ := hidden_symmetry_eigenpair
    hP.le (coordinateCharacter_unit P k) u C principalAxes hl hBase hC hax hr
    (fun i x => (hpos i x).le) J hJ hinner
  rw [huval] at hM hdL
  exact ⟨t,ht₁,ht₂,admission_of_smooth_eigencomponents hP k principalAxes principalAxes_injective
    V ha v hv hp hV Bnd hBnd hF hFp hfp hM hEig hd hdL⟩

end Maxwell.Separation.Smooth
