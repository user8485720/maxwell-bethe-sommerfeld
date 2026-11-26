import MaxwellND.CellCompact

/-! Removal of the magnetic component orthogonal to exterior derivatives at
each Fourier mode. This gives compactness for approximate first-order pairs. -/
noncomputable section
namespace MaxwellND.Cell
open Filter
open scoped Topology ENNReal InnerProductSpace
variable {n : ℕ}

private theorem magnetic_sq_sum (u : Magnetic n) :
    HasSum (fun m : Lattice n => ‖u m‖^2) (‖u‖^2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) u

private theorem norm_from_modes {u v : Magnetic n}
    (h : ∀ m, ‖u m‖ ≤ ‖v m‖) : ‖u‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact hasSum_le (fun m => pow_le_pow_left₀ (norm_nonneg _) (h m) 2)
    (magnetic_sq_sum u) (magnetic_sq_sum v)

private abbrev rangeAt (k : Symbol.Wavevector n) (m : Lattice n) :=
  LinearMap.range (exteriorMode (wave k m))

/-- Modewise orthogonal projection onto exact magnetic coefficients. The zero
wavevector projects to zero, so its constant harmonic modes are also controlled
by the nonzero-energy residual. -/
def projectExact (k : Symbol.Wavevector n) (B : Magnetic n) : Magnetic n :=
  ⟨fun m => (rangeAt k m).starProjection (B m), by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m =>
      pow_le_pow_left₀ (norm_nonneg _) ((rangeAt k m).norm_starProjection_apply_le (B m)) 2)
      (magnetic_sq_sum B).summable⟩

theorem projectExact_closed (k : Symbol.Wavevector n) (B : Magnetic n) : Closed k (projectExact k B) := by
  intro m
  obtain ⟨E, he⟩ := (rangeAt k m).starProjection_apply_mem (B m)
  have he' : exteriorMode (wave k m) E = projectExact k B m := he
  rw [← he']
  exact ⟨(Symbol.dElectric (wave k m) E).property, Symbol.magnetic_d_dElectric (wave k m) E⟩

theorem projectExact_norm_le (k : Symbol.Wavevector n) (B : Magnetic n) : ‖projectExact k B‖ ≤ ‖B‖ :=
  norm_from_modes fun m => (rangeAt k m).norm_starProjection_apply_le (B m)

theorem projectExact_codifferential {k : Symbol.Wavevector n} {B : Magnetic n} {D : Electric n}
    (ha : ∀ m, Alternating (B m)) (h : Codifferential k B D) :
    Codifferential k (projectExact k B) D := by
  intro m
  rw [← h m]
  apply ext_inner_right ℂ
  intro v
  have h0 := (rangeAt k m).starProjection_inner_eq_zero (B m) (exteriorMode (wave k m) v) ⟨v, rfl⟩
  rw [inner_sub_left, sub_eq_zero] at h0
  have hal := ((projectExact_closed k B) m).choose
  have hp := mode_green (wave k m) (projectExact k B m) v hal
  have hb := mode_green (wave k m) (B m) v (ha m)
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (hp.symm.trans (h0.symm.trans hb))

theorem projectExact_residual {k : Symbol.Wavevector n} {E : Electric n} {F : Magnetic n}
    (hF : Exterior k E F) (B : Magnetic n) (z : ℂ) :
    ‖z • (B - projectExact k B)‖ ≤ ‖F - z • B‖ := by
  apply norm_from_modes
  intro m
  let U := rangeAt k m
  have hmem : F m ∈ U := ⟨E m, hF m⟩
  have hproj := (Uᗮ).norm_starProjection_apply_le (z • B m - F m)
  rw [map_sub, map_smul, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_orthogonal_val] at hproj
  have hfix : U.starProjection (F m) = F m := U.starProjection_eq_self_iff.mpr hmem
  rw [hfix, sub_self, sub_zero, norm_sub_rev] at hproj
  exact hproj

/-- A vanishing second residual at frequencies uniformly bounded away from zero
allows the exact compactness theorem to apply without assuming magnetic closedness. -/
theorem exists_strong_subsequence_approximate (K M a : ℝ) (hM : 0 ≤ M) (ha : 0 < a)
    (k : ℕ → Symbol.Wavevector n) (z : ℕ → ℂ) (B F : ℕ → Magnetic n) (E D : ℕ → Electric n)
    (hk : ∀ j i, |k j i| ≤ K) (hz : ∀ j, a ≤ ‖z j‖)
    (halt : ∀ j m, Alternating (B j m)) (hD : ∀ j, Codifferential (k j) (B j) (D j))
    (hF : ∀ j, Exterior (k j) (E j) (F j))
    (hBn : ∀ j, ‖B j‖ ≤ M) (hDn : ∀ j, ‖D j‖ ≤ M)
    (hr : Tendsto (fun j => F j - z j • B j) atTop (𝓝 0)) :
    ∃ b : Magnetic n, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (B ∘ φ) atTop (𝓝 b) := by
  let P j := projectExact (k j) (B j)
  obtain ⟨b, φ, hφ, hp⟩ := exists_strong_subsequence_closed K M hM k P D hk
    (fun j => projectExact_closed _ _) (fun j => projectExact_codifferential (halt j) (hD j))
    (fun j => (projectExact_norm_le _ _).trans (hBn j)) hDn
  have herr : Tendsto (fun j => B j - P j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have hh (j : ℕ) : ‖B j - P j‖ ≤ a⁻¹ * ‖F j - z j • B j‖ := by
      have h := projectExact_residual (hF j) (B j) (z j)
      rw [norm_smul] at h
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ ha).mpr <| (by
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right (hz j) (norm_nonneg _)).trans h)
    apply squeeze_zero (fun _ => norm_nonneg _) hh
    simpa using hr.norm.const_mul a⁻¹
  refine ⟨b, φ, hφ, ?_⟩
  simpa [Function.comp_def] using (herr.comp hφ.tendsto_atTop).add hp
end MaxwellND.Cell
