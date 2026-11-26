import MaxwellND.PhysicalCellCorrector
import MaxwellND.SpatialFourier

/-! Real-space periodic correctors passed to the cell Fourier graphs. -/

noncomputable section

namespace MaxwellND.Cell

open MeasureTheory Filter
open scoped BigOperators ContDiff Topology

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n : ℕ}

private theorem axis_eq (i : Fin n) : fastAxis i = Floquet.axisVector i := by
  ext j
  simp [fastAxis, Floquet.axisVector, Pi.single_apply]

theorem phase_eq (k x : Physical.X n) : Physical.phase k x = Floquet.phase k x := rfl

theorem covD_eq (k : Physical.X n) (f : Physical.X n → ℂ) (i : Fin n) :
    Physical.covD k f i = Floquet.covD k i f := by
  funext x
  simp [Physical.covD, Floquet.covD, Floquet.partialD, axis_eq]

section PeriodicFields

variable {ι : Type*} [Fintype ι]

def profilesOnCell {F : ι → Physical.X n → ℂ}
    (hp : ∀ i, Floquet.Periodic 1 (F i)) (hc : ∀ i, Continuous (F i)) :
    ι → C(Torus n,ℂ) := fun i => Smooth.descendCell one_ne_zero (hp i) (hc i)

def physicalCoefficients {F : ι → Physical.X n → ℂ}
    (hp : ∀ i, Floquet.Periodic 1 (F i)) (hc : ∀ i, Continuous (F i)) : Coefficients n ι :=
  continuousCoefficients (profilesOnCell hp hc)

theorem physicalCoefficients_apply {F : ι → Physical.X n → ℂ}
    (hp : ∀ i, Floquet.Periodic 1 (F i)) (hc : ∀ i, Continuous (F i)) (m : Lattice n) (j : ι) :
    physicalCoefficients hp hc m j = Smooth.cellCoefficient one_ne_zero (hp j) (hc j) m :=
  continuousCoefficients_apply _ _ _

theorem physicalCoefficients_norm_le {F : ι → Physical.X n → ℂ}
    (hp : ∀ i, Floquet.Periodic 1 (F i)) (hc : ∀ i, Continuous (F i))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i x, ‖F i x‖ ≤ M) :
    ‖physicalCoefficients hp hc‖ ≤ Real.sqrt (Fintype.card ι) * M := by
  apply norm_continuousCoefficients_le _ hM
  intro j q
  obtain ⟨x, rfl⟩ := Smooth.cellProjection_surjective (d := n) (show (1:ℝ) ≠ 0 by norm_num) q
  simpa [profilesOnCell] using hb j x

end PeriodicFields

def fourierAt (m : Lattice n) : C(Torus n,ℂ) →ₗ[ℂ] ℂ where
  toFun F := (scalarFourier n).symm (F.toLp 2 volume ℂ) m
  map_add' F G := by
    change (scalarFourier n).symm (ContinuousMap.toLp 2 volume ℂ (F+G)) m = _
    simp [map_add, Pi.add_apply]
  map_smul' a F := by
    change (scalarFourier n).symm (ContinuousMap.toLp 2 volume ℂ (a • F)) m = _
    simp [map_smul, lp.coeFn_smul, Pi.smul_apply]

theorem fourierAt_apply (m : Lattice n) (F : C(Torus n,ℂ)) :
    fourierAt m F = UnitAddTorus.mFourierCoeff F m := by
  change UnitAddTorus.mFourierBasis.repr (F.toLp 2 volume ℂ) m =
    UnitAddTorus.mFourierCoeff F m
  rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierCoeff_toLp]

private theorem coeff_covD (k : Physical.X n) {f : Physical.X n → ℂ}
    (hp : Floquet.Periodic 1 f) (hc : ContDiff ℝ 2 f) (i : Fin n) (m : Lattice n) :
    Smooth.cellCoefficient one_ne_zero (hp.covD k i) (Smooth.contDiff_covD k i hc).continuous m =
      (Complex.I * (Cell.wave k m i : ℂ)) *
        Smooth.cellCoefficient one_ne_zero hp hc.continuous m := by
  simpa [Smooth.wave, Cell.wave, add_comm] using
    Smooth.cellCoefficient_covD one_ne_zero hp hc k i m

theorem exterior_gradient (k : Physical.X n) {f : Physical.X n → ℂ}
    (hp : Floquet.Periodic 1 f) (hc : ContDiff ℝ 2 f) :
    Exterior k (physicalCoefficients (F := fun i => Floquet.covD k i f)
      (fun i => hp.covD k i) (fun i => (Smooth.contDiff_covD k i hc).continuous)) 0 := by
  intro m
  apply PiLp.ext
  rintro ⟨i,j⟩
  change Complex.I * ((Cell.wave k m i : ℂ) * _ - (Cell.wave k m j : ℂ) * _) = 0
  simp only [physicalCoefficients_apply, coeff_covD k hp hc]
  ring

theorem periodic_flux (k : Physical.X n) {S : Fin n → Fin n → Physical.X n → ℂ}
    (hp : ∀ j l, Floquet.Periodic 1 (S j l)) (_hc : ∀ j l, ContDiff ℝ 2 (S j l))
    (l : Fin n) : Floquet.Periodic 1 (fun x => -∑ j, Floquet.covD k j (S j l) x) := by
  intro m x
  change -(∑ j, Floquet.covD k j (S j l) (x + Floquet.latticeVector 1 m)) =
    -(∑ j, Floquet.covD k j (S j l) x)
  rw [neg_inj]
  apply Finset.sum_congr rfl
  intro j _
  exact (hp j l).covD k j m x

theorem continuous_flux (k : Physical.X n) {S : Fin n → Fin n → Physical.X n → ℂ}
    (hc : ∀ j l, ContDiff ℝ 2 (S j l)) (l : Fin n) :
    Continuous (fun x => -∑ j, Floquet.covD k j (S j l) x) := by
  exact (continuous_finset_sum _ (fun j _ => (Smooth.contDiff_covD k j (hc j l)).continuous)).neg

theorem codifferential_of_physical (k : Physical.X n)
    {S : Fin n → Fin n → Physical.X n → ℂ}
    (hp : ∀ j l, Floquet.Periodic 1 (S j l)) (hc : ∀ j l, ContDiff ℝ 2 (S j l)) :
    Codifferential k
      (physicalCoefficients (F := fun jl : Fin n × Fin n => S jl.1 jl.2)
        (fun jl => hp jl.1 jl.2) (fun jl => (hc jl.1 jl.2).continuous))
      (physicalCoefficients (F := fun l x => -∑ j, Floquet.covD k j (S j l) x)
        (periodic_flux k hp hc) (continuous_flux k hc)) := by
  intro m
  apply PiLp.ext
  intro l
  let F (j : Fin n) :=
    Smooth.descendCell one_ne_zero ((hp j l).covD k j) (Smooth.contDiff_covD k j (hc j l)).continuous
  have hsum : Smooth.descendCell one_ne_zero (periodic_flux k hp hc l) (continuous_flux k hc l) =
      -(∑ j, F j) := by
    ext q
    obtain ⟨x, rfl⟩ := Smooth.cellProjection_surjective (d := n) (show (1:ℝ) ≠ 0 by norm_num) q
    simp [F]
  change -Complex.I * ∑ j, (Cell.wave k m j : ℂ) * _ = _
  rw [physicalCoefficients_apply]
  unfold Smooth.cellCoefficient
  rw [hsum, ← fourierAt_apply, map_neg, map_sum]
  have hterm (j : Fin n) : fourierAt m (F j) =
      (Complex.I * (Cell.wave k m j : ℂ)) *
        Smooth.cellCoefficient one_ne_zero (hp j l) (hc j l).continuous m := by
    rw [fourierAt_apply]
    exact coeff_covD k (hp j l) (hc j l) j m
  simp only [hterm, physicalCoefficients_apply, Finset.mul_sum, Finset.sum_neg_distrib,
    mul_assoc, neg_mul]

theorem alternating_of_physical {S : Fin n → Fin n → Physical.X n → ℂ}
    (hp : ∀ j l, Floquet.Periodic 1 (S j l)) (hc : ∀ j l, Continuous (S j l))
    (ha : ∀ j l x, S l j x = -S j l x) (m : Lattice n) :
    Alternating (physicalCoefficients (F := fun jl : Fin n × Fin n => S jl.1 jl.2)
      (fun jl => hp jl.1 jl.2) (fun jl => hc jl.1 jl.2) m) := by
  intro j l
  rw [physicalCoefficients_apply, physicalCoefficients_apply]
  have hS : Smooth.descendCell one_ne_zero (hp l j) (hc l j) =
      -Smooth.descendCell one_ne_zero (hp j l) (hc j l) := by
    ext q
    obtain ⟨x, rfl⟩ := Smooth.cellProjection_surjective (d := n) (show (1:ℝ) ≠ 0 by norm_num) q
    simpa using ha j l x
  unfold Smooth.cellCoefficient
  rw [hS, ← fourierAt_apply, map_neg, fourierAt_apply]

theorem real_periodic_complex {f : Physical.X n → ℝ}
    (hp : Physical.LatticePeriodic 1 f) : Floquet.Periodic 1 (fun x => (f x : ℂ)) :=
  fun m x => congrArg Complex.ofReal (hp m x)

private def complexOnCell {f : Physical.X n → ℝ}
    (hp : Physical.LatticePeriodic 1 f) (hc : Continuous f) : C(Torus n,ℂ) :=
  Smooth.descendCell one_ne_zero (real_periodic_complex hp) (Complex.continuous_ofReal.comp hc)

def realOnCell {f : Physical.X n → ℝ}
    (hp : Physical.LatticePeriodic 1 f) (hc : Continuous f) : C(Torus n,ℝ) where
  toFun q := (complexOnCell hp hc q).re
  continuous_toFun := Complex.continuous_re.comp (complexOnCell hp hc).continuous

theorem realOnCell_projection {f : Physical.X n → ℝ}
    (hp : Physical.LatticePeriodic 1 f) (hc : Continuous f) (x : Physical.X n) :
    realOnCell hp hc (Smooth.cellProjection 1 x) = f x := by
  simp [realOnCell, complexOnCell]

theorem realOnCell_aeBound {f : Physical.X n → ℝ}
    (hp : Physical.LatticePeriodic 1 f) (hc : Continuous f) :
    ∀ᵐ q ∂volume, |realOnCell hp hc q| ≤ ‖realOnCell hp hc‖ :=
  ae_of_all _ (fun q => by simpa only [Real.norm_eq_abs] using
    ContinuousMap.norm_coe_le_norm (realOnCell hp hc) q)

/-- The actual oscillatory scalar multiplier at microfrequency (N+1) on the unit cell. -/
def oscillatoryMaterial {c : ℝ} (hc : 0 < c) (lam : Physical.Diagonal n)
    (hs : ∀ j, ContDiff ℝ ∞ (lam j)) (hr : ∀ j x, 0 < lam j x ∧ lam j x < c)
    (hp : ∀ j, Physical.LatticePeriodic 1 (lam j)) (N : ℕ) : Electric n →L[ℂ] Electric n :=
  let hper : Physical.LatticePeriodic 1 (Physical.scalar c lam (N+1)) := by
    have hcast : ∀ j, Physical.LatticePeriodic ((1:ℕ):ℝ) (lam j) := by
      simpa only [Nat.cast_one] using hp
    simpa only [Nat.cast_one] using Physical.scalar_periodic c lam (P := 1) hcast (N+1)
  let hcon := (Physical.scalar_smooth hc lam hs hr (N+1)).continuous
  let a := realOnCell hper hcon
  scalarMaterial a a.continuous.aemeasurable (realOnCell_aeBound hper hcon)

/-- The diagonal slow profile as an actual Fourier-cell multiplier. -/
def slowMaterial (lam : Physical.Diagonal n) (hs : ∀ j, Continuous (lam j))
    (hp : ∀ j, Physical.LatticePeriodic 1 (lam j)) : Electric n →L[ℂ] Electric n :=
  let a (j : Fin n) := realOnCell (hp j) (hs j)
  diagonalMaterial (fun j => a j) (fun j => (a j).continuous.aemeasurable)
    (M := ∑ j, ‖a j‖)
    (fun j => (realOnCell_aeBound (hp j) (hs j)).mono fun _ h => h.trans <|
      Finset.single_le_sum (f := fun i => ‖a i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j))

end MaxwellND.Cell
