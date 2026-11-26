import Maxwell.Separation
import Maxwell.HillExistence

/-! # Restriction of a smooth axial eigenfunction to a Hill equation -/

noncomputable section
namespace Maxwell.Separation.Smooth

private def axisLine (i : Axis) (x : X) (s : ℝ) : X := x + (s - x i) • dir i

private theorem axisLine_coord (i : Axis) (x : X) (s : ℝ) : axisLine i x s i = s := by
  simp [axisLine, dir]

private theorem axisLine_shift (i : Axis) (x : X) (s T : ℝ) :
    axisLine i x (s+T) = axisLine i x s + T • dir i := by
  rw [axisLine, axisLine, show s + T - x i = (s - x i) + T by ring, add_smul, add_assoc]

private theorem hasDerivAt_axisLine (i : Axis) (x : X) (s : ℝ) :
    HasDerivAt (axisLine i x) (dir i) s := by
  change HasDerivAt (fun t : ℝ => x + (t - x i) • dir i) (dir i) s
  simpa only [id_eq, one_smul] using
    ((((hasDerivAt_id s).sub_const (x i)).smul_const (dir i)).const_add x)

private theorem hasDerivAt_slice (g : A) (i : Axis) (x : X) (s : ℝ) :
    HasDerivAt (fun r => g.val (axisLine i x r)) ((partialDer i g).val (axisLine i x s)) s :=
  (differentiable g _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_axisLine i x s)

/-- An axial differential equation on a nonzero three-dimensional Bloch function forces
the exact fixed-phase Hill discriminant on the line. The slice passes through any point
at which the field is nonzero. -/
theorem discriminant_of_axial_equation {T θ : ℝ} (hT : 0 < T) (i : Axis)
    (q : ℝ → ℝ) (hq : Continuous q) (hp : Function.Periodic q T)
    (g : A) (hg : g ≠ 0)
    (hphase : ∀ x, g.val (x + T • dir i) = Complex.exp ((θ : ℂ) * Complex.I) * g.val x)
    (heq : ∀ x : X, (partialDer i (partialDer i g)).val x = (q (x i) : ℂ) * g.val x) :
    Hill.discriminant hq hT hp = 2 * Real.cos θ := by
  obtain ⟨x, hx⟩ : ∃ x : X, g.val x ≠ 0 := by
    by_contra! h
    exact hg (Subtype.ext (funext h))
  let y : Hill.Solution q :=
    { u := fun s => g.val (axisLine i x s)
      du := fun s => (partialDer i g).val (axisLine i x s)
      hu := hasDerivAt_slice g i x
      hdu := fun s => by
        simpa only [heq, axisLine_coord] using hasDerivAt_slice (partialDer i g) i x s }
  let ρ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hy : ∀ s : ℝ, y.u (s+T) = ρ * y.u s := fun s => by
    change g.val (axisLine i x (s+T)) = ρ * g.val (axisLine i x s)
    rw [axisLine_shift, hphase]
  have hyd (s : ℝ) : y.du (s+T) = ρ * y.du s := by
    have h₁ : HasDerivAt (fun t => y.u (t + T)) (y.du (s+T)) s := (y.hu (s+T)).comp_add_const s T
    rw [show (fun t => y.u (t + T)) = (fun t => ρ * y.u t) from funext hy] at h₁
    exact h₁.unique ((y.hu s).const_mul ρ)
  refine (Hill.fixed_phase_of_continuous_criterion hq hT hp θ).mpr ⟨y, ?_, ?_⟩
  · intro h0
    obtain ⟨b,hb⟩ := Hill.exists_normalized_pair hq hT hp
    have hs := Hill.state_eq_transfer b hb y (x i)
    rw [h0, Matrix.mulVec_zero] at hs
    have hz := congrFun hs 0
    change g.val (axisLine i x (x i)) = 0 at hz
    exact hx (by simpa [axisLine] using hz)
  · intro s
    funext j
    fin_cases j
    · exact hy s
    · exact hyd s

/-- For a genuine coordinate potential the axial Schrödinger eigenrelation gives the
Hill coefficient with the sign convention used by the Maxwell separation. -/
theorem discriminant_of_axial_eigenfunction {T θ t μ : ℝ} (hT : 0 < T) (i : Axis)
    (l : Vector ℝ) (V : Vector A) (v : ℝ → ℝ) (hv : Continuous v) (hp : Function.Periodic v T)
    (hV : ∀ x, (V i).val x = (v (x i) : ℂ))
    (g : A) (hg : g ≠ 0)
    (hphase : ∀ x, g.val (x + T • dir i) = Complex.exp ((θ : ℂ) * Complex.I) * g.val x)
    (he : axialOperator calculus V l t i g = c μ * g) :
    Hill.discriminant (q := fun s => -(t-l i) * v s - μ) (by fun_prop) hT
      (fun s => by simp only [hp s]) = 2 * Real.cos θ := by
  apply discriminant_of_axial_equation hT i _ _ _ g hg hphase
  intro x
  have hx := congrArg (fun f : A => f.val x) he
  change -((partialDer i (partialDer i g)).val x) - ((t - l i : ℝ) : ℂ) *
    (V i).val x * g.val x = (μ : ℂ) * g.val x at hx
  rw [hV] at hx
  push_cast at hx ⊢
  linear_combination -hx

end Maxwell.Separation.Smooth
