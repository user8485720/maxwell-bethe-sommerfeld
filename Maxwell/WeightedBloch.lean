import Maxwell.BlochInner
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The dielectric inner product on smooth vector Bloch fields -/
noncomputable section
namespace Maxwell.Separation.Smooth
open scoped ContDiff InnerProductSpace

private def weightRoot (w : A) (hw : ∀ x, 0 < (w.val x).re) : A :=
  ⟨fun x => ((Real.sqrt (w.val x).re : ℝ) : ℂ), Complex.ofRealCLM.contDiff.comp
    ((Complex.reCLM.contDiff.comp (smooth w)).sqrt fun x => (hw x).ne')⟩

private theorem weightRoot_bloch {P : ℝ} {ρ : Vector ℂ} {g w : A} (hw : ∀ x, 0 < (w.val x).re)
    (hp : w ∈ blochSpace P 1) (hg : g ∈ blochSpace P ρ) :
    weightRoot w hw * g ∈ blochSpace P ρ := by
  intro i x
  change (Real.sqrt (w.val (x + P • dir i)).re : ℂ) * g.val (x + P • dir i) =
    ρ i * ((Real.sqrt (w.val x).re : ℂ) * g.val x)
  simp only [hp i x, Pi.one_apply, one_mul, hg i x]
  ring

/-- Multiplication by the componentwise positive square root embeds the weighted
physical inner product into three copies of cell L². -/
theorem exists_weightedCellEmbedding {P : ℝ} (hP : 0 < P) {ρ : Vector ℂ}
    (hρ : ∀ i, star (ρ i) * ρ i = 1) (w : Vector A)
    (hreal : ∀ i x, star ((w i).val x) = (w i).val x)
    (hpos : ∀ i x, 0 < ((w i).val x).re) (hp : ∀ i, w i ∈ blochSpace P 1)
    (U : Submodule ℝ (Vector A)) (hU : ∀ f ∈ U, ∀ i, f i ∈ blochSpace P ρ) :
    ∃ J : U →ₗ[ℝ] PiLp 2 (fun _ : Axis => PhysicalCellL2 P), Function.Injective J ∧
      ∀ f g : U, inner ℝ (J f) (J g) = ∑ i, energyForm P w i f.val g.val := by
  let a (i : Axis) := weightRoot (w i) (hpos i)
  let W (f : U) (i : Axis) := a i * f.val i
  let J : U →ₗ[ℝ] PiLp 2 (fun _ : Axis => PhysicalCellL2 P) :=
    { toFun := fun f => WithLp.toLp 2 (fun i => smoothCellL2 P (W f i))
      map_add' := fun f g => PiLp.ext fun i => by
        change smoothCellL2 P (a i * (f.val i + g.val i)) = _
        rw [mul_add, map_add]
        rfl
      map_smul' := fun r f => PiLp.ext fun i => by
        change smoothCellL2 P (a i * (r • f.val i)) = _
        rw [mul_smul_comm, map_smul]
        rfl }
  have hW (f : U) (i : Axis) : W f i ∈ blochSpace P ρ :=
    weightRoot_bloch (hpos i) (hp i) (hU _ f.property i)
  refine ⟨J, ?_, ?_⟩
  · intro f g h
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext x
    have h' := congrArg (fun v : PiLp 2 (fun _ : Axis => PhysicalCellL2 P) => v i) h
    have hh := blochCellL2_injective hP hρ
      (a₁ := ⟨W f i, hW f i⟩) (a₂ := ⟨W g i, hW g i⟩) h'
    have hx := congrArg (fun v : blochSpace P ρ => v.val.val x) hh
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hpos i x)).ne') hx
  · intro f g
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℝ (smoothCellL2 P (W f i)) (smoothCellL2 P (W g i)) = _
    rw [inner_smoothCellL2, energyForm]
    congr 2
    apply Subtype.ext
    funext x
    change star (((Real.sqrt ((w i).val x).re : ℝ) : ℂ) * (f.val i).val x) *
      (((Real.sqrt ((w i).val x).re : ℝ) : ℂ) * (g.val i).val x) =
      star ((f.val i).val x) * ((w i).val x * (g.val i).val x)
    have hr := (Complex.conj_eq_iff_re.mp (hreal i x))
    have hsq : (((Real.sqrt ((w i).val x).re : ℝ) : ℂ))^2 = (w i).val x := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hpos i x).le, hr]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    linear_combination ((starRingEnd ℂ) ((f.val i).val x) * (g.val i).val x) * hsq

end Maxwell.Separation.Smooth
