import Maxwell.Grating

/-! # The scalar Hill discriminant on the real line

The monodromy of a normalized real fundamental pair has a unit Floquet
multiplier exactly when its trace lies in the closed interval [-2,2].
The scalar solution and its first derivative below are functions on all of ℝ.
-/

noncomputable section

open Matrix ComplexConjugate

namespace Maxwell.Hill

abbrev Mat := Maxwell.Grating.Mat
abbrev CMat := Matrix (Fin 2) (Fin 2) ℂ
abbrev Vec := Fin 2 → ℂ

def complexify (M : Mat) : CMat := M.map Complex.ofReal

/-- The Cauchy data of a Floquet mode are a nonzero complex eigenvector. -/
def IsMultiplier (M : Mat) (z : ℂ) : Prop :=
  ∃ v : Vec, v ≠ 0 ∧ complexify M *ᵥ v = z • v

theorem multiplier_iff_characteristic (M : Mat) (z : ℂ) :
    IsMultiplier M z ↔ z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) = 0 := by
  have hc : (complexify M - z • (1 : CMat)).det =
      z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) := by
    simp [complexify, Matrix.det_fin_two, Matrix.trace_fin_two]
    ring
  rw [← hc, ← Matrix.exists_mulVec_eq_zero_iff]
  simp [IsMultiplier, Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero]

private theorem unit_root_iff (t : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    z ^ 2 - (t : ℂ) * z + 1 = 0 ↔ t = 2 * z.re := by
  have hn : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hz' : z ≠ 0 := by intro e; simp [e] at hz
  constructor
  · intro hp
    have h : ((t : ℂ) - (z + conj z)) * z = 0 := by linear_combination -hp - hn
    have h' := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hz')
    rw [Complex.add_conj] at h'
    exact_mod_cast h'
  · intro h
    have h' : (t : ℂ) = z + conj z := by rw [Complex.add_conj, h]
    rw [h']
    linear_combination -hn

/-- The discriminant criterion includes both parabolic endpoints. -/
theorem discriminant_iff_unit_multiplier (M : Mat) (hdet : M.det = 1) :
    |M.trace| ≤ 2 ↔ ∃ z : ℂ, ‖z‖ = 1 ∧ IsMultiplier M z := by
  constructor
  · intro ht
    let a := M.trace / 2
    have ha : -1 ≤ a ∧ a ≤ 1 := by
      obtain ⟨hl, hr⟩ := abs_le.mp ht
      exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
    have hrad : 0 ≤ 1 - a ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ 1+a by linarith [ha.1]) (show 0 ≤ 1-a by linarith [ha.2])]
    let z : ℂ := ⟨a, Real.sqrt (1-a^2)⟩
    have hz : ‖z‖ = 1 := by
      have hs := Complex.sq_norm z
      rw [Complex.normSq_apply] at hs
      change ‖z‖ ^ 2 = a*a + Real.sqrt (1-a^2) * Real.sqrt (1-a^2) at hs
      nlinarith [Real.sq_sqrt hrad, norm_nonneg z]
    refine ⟨z, hz, (multiplier_iff_characteristic M z).mpr ?_⟩
    rw [hdet, Complex.ofReal_one, unit_root_iff _ _ hz]
    change M.trace = 2 * (M.trace / 2)
    ring
  · rintro ⟨z, hz, hv⟩
    have hp := (multiplier_iff_characteristic M z).mp hv
    rw [hdet, Complex.ofReal_one, unit_root_iff _ _ hz] at hp
    rw [hp, abs_mul]
    have := Complex.abs_re_le_norm z
    norm_num at *
    linarith


/-- A classical solution of y'' = qy with complex Cauchy data. -/
structure Solution (q : ℝ → ℝ) where
  u : ℝ → ℂ
  du : ℝ → ℂ
  hu : ∀ x, HasDerivAt u (du x) x
  hdu : ∀ x, HasDerivAt du ((q x : ℂ) * u x) x

abbrev BasisPair := Maxwell.Grating.SolutionPair

def Solution.state {q : ℝ → ℝ} (y : Solution q) (x : ℝ) : Vec := ![y.u x, y.du x]

/-- The column combination of the real fundamental pair with data w. -/
def fromData {q : ℝ → ℝ} (s : BasisPair q) (w : Vec) : Solution q where
  u x := (s.u x : ℂ) * w 0 + (s.v x : ℂ) * w 1
  du x := (s.du x : ℂ) * w 0 + (s.dv x : ℂ) * w 1
  hu x := ((s.hu x).ofReal_comp.mul_const _).add ((s.hv x).ofReal_comp.mul_const _)
  hdu x := by
    convert ((s.hdu x).ofReal_comp.mul_const (w 0)).add ((s.hdv x).ofReal_comp.mul_const (w 1)) using 1
    push_cast
    ring

theorem fromData_state {q : ℝ → ℝ} (s : BasisPair q) (w : Vec) (x : ℝ) :
    (fromData s w).state x = complexify (s.state x) *ᵥ w := by
  ext i
  fin_cases i <;> simp [Solution.state, fromData, complexify, Maxwell.Grating.SolutionPair.state,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem mixed_wronskian {q : ℝ → ℝ} (y : Solution q) {f df : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (df x) x) (hdf : ∀ x, HasDerivAt df (q x * f x) x)
    (x : ℝ) :
    (f x : ℂ) * y.du x - (df x : ℂ) * y.u x =
    (f 0 : ℂ) * y.du 0 - (df 0 : ℂ) * y.u 0 := by
  let W := fun t : ℝ => (f t : ℂ) * y.du t - (df t : ℂ) * y.u t
  have hd (t : ℝ) : HasDerivAt W 0 t := by
    convert (((hf t).ofReal_comp.mul (y.hdu t)).sub ((hdf t).ofReal_comp.mul (y.hu t))) using 1
    push_cast
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) x 0

private theorem initial_entries {q : ℝ → ℝ} (s : BasisPair q) (hs : s.state 0 = 1) :
    s.u 0 = 1 ∧ s.v 0 = 0 ∧ s.du 0 = 0 ∧ s.dv 0 = 1 := by
  have h (i j : Fin 2) := congrArg (fun A : Mat => A i j) hs
  simpa [Maxwell.Grating.SolutionPair.state] using
    (show _ ∧ _ ∧ _ ∧ _ from ⟨h 0 0, h 0 1, h 1 0, h 1 1⟩)

/-- Every classical solution is propagated by the normalized real fundamental matrix.
The proof uses constancy of both mixed Wronskians. -/
theorem state_eq_transfer {q : ℝ → ℝ} (s : BasisPair q) (hs : s.state 0 = 1)
    (y : Solution q) (x : ℝ) :
    y.state x = complexify (s.state x) *ᵥ y.state 0 := by
  obtain ⟨hu,hv,hdu,hdv⟩ := initial_entries s hs
  have h₁ := mixed_wronskian y s.hu s.hdu x
  have h₂ := mixed_wronskian y s.hv s.hdv x
  simp [hu,hv,hdu,hdv] at h₁ h₂
  have hr := s.det_state_one hs x
  rw [Maxwell.Grating.SolutionPair.state, Matrix.det_fin_two_of] at hr
  have hc : (s.u x : ℂ) * (s.dv x : ℂ) - (s.v x : ℂ) * (s.du x : ℂ) = 1 := by exact_mod_cast hr
  ext i
  fin_cases i <;>
    simp [Solution.state, complexify, Maxwell.Grating.SolutionPair.state,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · linear_combination (s.v x : ℂ) * h₁ - (s.u x : ℂ) * h₂ - y.u x * hc
  · linear_combination (s.dv x : ℂ) * h₁ - (s.du x : ℂ) * h₂ - y.du x * hc

/-- Translating by a coefficient period gives another solution of the same equation. -/
def Solution.shift {q : ℝ → ℝ} (y : Solution q) (T : ℝ) (hp : Function.Periodic q T) :
    Solution q where
  u x := y.u (x+T)
  du x := y.du (x+T)
  hu x := (y.hu (x+T)).comp_add_const x T
  hdu x := by simpa [hp x] using (y.hdu (x+T)).comp_add_const x T

@[simp] theorem complexify_one : complexify 1 = 1 := by
  ext i j
  simp [complexify, Matrix.one_apply]
  split <;> simp_all

/-- Period propagation on the whole real line follows from periodicity of q. -/
theorem shift_state_eq_transfer {q : ℝ → ℝ} (s : BasisPair q) (hs : s.state 0 = 1)
    (y : Solution q) (T : ℝ) (hp : Function.Periodic q T) (x : ℝ) :
    y.state (x+T) = complexify (s.state x) *ᵥ y.state T := by
  simpa [Solution.state, Solution.shift] using state_eq_transfer s hs (y.shift T hp) x

/-- An endpoint multiplier propagates both the value and derivative at every real
coordinate, through positive and negative periods alike. -/
theorem quasiperiodic_of_multiplier_data {q : ℝ → ℝ} (s : BasisPair q) (hs : s.state 0 = 1)
    (y : Solution q) (T : ℝ) (hp : Function.Periodic q T) (z : ℂ)
    (hy : complexify (s.state T) *ᵥ y.state 0 = z • y.state 0) (x : ℝ) :
    y.state (x+T) = z • y.state x := by
  rw [shift_state_eq_transfer s hs y T hp, state_eq_transfer s hs y T, hy,
    Matrix.mulVec_smul, ← state_eq_transfer s hs y x]

/-- Endpoint and global Bloch conditions agree for every prescribed multiplier. -/
theorem multiplier_iff_bloch_solution {q : ℝ → ℝ} (s : BasisPair q) (hs : s.state 0 = 1)
    (T : ℝ) (hp : Function.Periodic q T) (z : ℂ) :
    IsMultiplier (s.state T) z ↔ ∃ y : Solution q,
      y.state 0 ≠ 0 ∧ ∀ x, y.state (x+T) = z • y.state x := by
  constructor
  · rintro ⟨w,hw,he⟩
    have hi : (fromData s w).state 0 = w := by simp [fromData_state, hs]
    refine ⟨fromData s w,(by rwa [hi]),quasiperiodic_of_multiplier_data s hs _ T hp z ?_⟩
    simpa [hi] using he
  · rintro ⟨y,hw,hp'⟩
    refine ⟨y.state 0,hw,?_⟩
    simpa [← state_eq_transfer s hs y] using hp' 0

/-- The Hill discriminant criterion for existence of a global classical Bloch
solution with nonzero Cauchy data. The fundamental pair is normalized at zero. -/
theorem discriminant_iff_bloch_solution {q : ℝ → ℝ} (s : BasisPair q) (hs : s.state 0 = 1)
    (T : ℝ) (hp : Function.Periodic q T) :
    |(s.state T).trace| ≤ 2 ↔ ∃ (z : ℂ) (y : Solution q),
      ‖z‖ = 1 ∧ y.state 0 ≠ 0 ∧ ∀ x, y.state (x+T) = z • y.state x := by
  simp_rw [discriminant_iff_unit_multiplier _ (s.det_state_one hs T),
    multiplier_iff_bloch_solution s hs T hp]
  aesop

/-- The entire fixed-phase fiber is characterized by Δ(E) = 2 cos θ. -/
theorem fixed_phase_criterion {q : ℝ → ℝ} (s : BasisPair q) (hs : s.state 0 = 1)
    (T : ℝ) (hp : Function.Periodic q T) (θ : ℝ) :
    (s.state T).trace = 2 * Real.cos θ ↔ ∃ y : Solution q,
      y.state 0 ≠ 0 ∧ ∀ x, y.state (x+T) = Complex.exp ((θ : ℂ)*Complex.I) • y.state x := by
  rw [← multiplier_iff_bloch_solution s hs T hp, multiplier_iff_characteristic,
    s.det_state_one hs, Complex.ofReal_one,
    unit_root_iff _ _ (Complex.norm_exp_ofReal_mul_I _), Complex.exp_ofReal_mul_I_re]

/-- Composition of the real fundamental matrix across a period. -/
theorem fundamental_period {q : ℝ → ℝ} (s : BasisPair q) (hs : s.state 0 = 1)
    (T : ℝ) (hp : Function.Periodic q T) (x : ℝ) :
    s.state (x+T) = s.state x * s.state T := by
  have hc : complexify (s.state (x+T)) = complexify (s.state x) * complexify (s.state T) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro w
    simpa only [fromData_state, Matrix.mulVec_mulVec] using
      shift_state_eq_transfer s hs (fromData s w) T hp x
  ext i j
  have he := congrArg (fun A : CMat => A i j) hc
  simp [complexify, Matrix.mul_apply, Fin.sum_univ_two] at he ⊢
  exact_mod_cast he

/-- The transfer through a block repeated n times is the nth matrix power. -/
theorem fundamental_nat_period {q : ℝ → ℝ} (s : BasisPair q) (hs : s.state 0 = 1)
    (T : ℝ) (hp : Function.Periodic q T) (x : ℝ) (n : ℕ) :
    s.state (x+n*T) = s.state x * s.state T ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, fundamental_period s hs T hp, ih,
      pow_succ, mul_assoc]

private def wedge (v w : Vec) : ℂ := v 0 * w 1 - v 1 * w 0

private theorem wedge_transfer (A : CMat) (v w : Vec) :
    wedge (A *ᵥ v) (A *ᵥ w) = A.det * wedge v w := by
  simp [wedge, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private theorem dependent_of_wedge_zero (v w : Vec) (hv : v ≠ 0) (h : wedge v w = 0) :
    ∃ c : ℂ, w = c • v := by
  unfold wedge at h
  by_cases h₀ : v 0 = 0
  · have h₁ : v 1 ≠ 0 := by
      intro e
      apply hv
      ext i
      fin_cases i <;> simp [h₀,e]
    have hw₀ : w 0 = 0 := by simpa [h₀,h₁] using h
    refine ⟨w 1 / v 1, ?_⟩
    ext i
    fin_cases i <;> simp [h₀,h₁,hw₀]
  · refine ⟨w 0 / v 0, ?_⟩
    ext i
    fin_cases i <;> simp [h₀]
    field_simp
    linear_combination h

/-- For a nonreal unit multiplier the Bloch eigenspace is a complex line.
The conclusion identifies both Cauchy components at every real point. -/
theorem bloch_geometric_simplicity {q : ℝ → ℝ} (s : BasisPair q) (hs : s.state 0 = 1)
    (T : ℝ) {z : ℂ} (hz : z ^ 2 ≠ 1) (y₁ y₂ : Solution q) (hy : y₁.state 0 ≠ 0)
    (hy₁ : y₁.state T = z • y₁.state 0) (hy₂ : y₂.state T = z • y₂.state 0) :
    ∃ c : ℂ, ∀ x, y₂.state x = c • y₁.state x := by
  have hd : (complexify (s.state T)).det = 1 := by
    have h := s.det_state_one hs T
    simp [complexify, Matrix.det_fin_two] at h ⊢
    exact_mod_cast h
  have hw := wedge_transfer (complexify (s.state T)) (y₁.state 0) (y₂.state 0)
  rw [← state_eq_transfer s hs y₁, ← state_eq_transfer s hs y₂, hy₁, hy₂, hd, one_mul] at hw
  have hzero : (z ^ 2 - 1) * wedge (y₁.state 0) (y₂.state 0) = 0 := by
    simp only [wedge, Pi.smul_apply, smul_eq_mul] at hw ⊢
    linear_combination hw
  obtain ⟨c,hc⟩ := dependent_of_wedge_zero _ _ hy
    ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hz))
  exact ⟨c,fun x => by
    rw [state_eq_transfer s hs y₂ x, hc, Matrix.mulVec_smul, ← state_eq_transfer s hs y₁ x]⟩

/-- Simplicity for each interior phase used in the ordered-band argument. -/
theorem interior_phase_simple {q : ℝ → ℝ} (s : BasisPair q) (hs : s.state 0 = 1)
    (T θ : ℝ) (hθ : 0 < θ) (hπ : θ < Real.pi)
    (y₁ y₂ : Solution q) (hy : y₁.state 0 ≠ 0)
    (hy₁ : y₁.state T = Complex.exp ((θ : ℂ)*Complex.I) • y₁.state 0)
    (hy₂ : y₂.state T = Complex.exp ((θ : ℂ)*Complex.I) • y₂.state 0) :
    ∃ c : ℂ, ∀ x, y₂.state x = c • y₁.state x := by
  apply bloch_geometric_simplicity s hs T _ y₁ y₂ hy hy₁ hy₂
  intro e
  have hi := Real.sin_pos_of_pos_of_lt_pi hθ hπ
  rcases sq_eq_one_iff.mp e with e | e <;>
    apply hi.ne' <;> simpa [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im e

end Maxwell.Hill
