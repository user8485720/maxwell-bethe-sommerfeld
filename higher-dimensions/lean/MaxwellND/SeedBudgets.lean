import MaxwellND.Gratings

/-! # Numerical budgets for the two-stage Hill seed in every dimension -/

namespace MaxwellND

noncomputable section

private def poleCost (D : ℕ) : ℝ :=
  4 + (D : ℝ) + 2*(D : ℝ)^2

def seedPoleError (D P : ℕ) : ℝ :=
  poleCost D * poleTolerance D P

def seedRegularFactor (D : ℕ) (v τ : ℝ) : ℝ :=
  4*((D : ℝ)+1) + 16*(D : ℝ)^2*(((D : ℝ)+1)*v)*((D : ℝ)+1)/τ

/-- The second grating budget is fixed once the native first period is known. -/
def seedRegularBudget (D P : ℕ) (v : ℝ) : ℝ :=
  min (1/(4*((D : ℝ)+1))) (1/(16*(D : ℝ)*seedRegularFactor D v (poleTolerance D P)))

theorem seedRegularFactor_pos (D P : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    0 < seedRegularFactor D v (poleTolerance D P) := by
  have hτ := poleTolerance_pos D P
  unfold seedRegularFactor
  positivity

theorem seedRegularBudget_pos {D : ℕ} (hD : 2 ≤ D) (P : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    0 < seedRegularBudget D P v := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hD)
  have hf := seedRegularFactor_pos D P hv
  unfold seedRegularBudget
  exact lt_min (by positivity) (by positivity)

structure SeedNumericBounds (D P Q : ℕ) (v ζ w₁ w₂ : ℝ) : Prop where
  tau_pos : 0 < poleTolerance D P
  tau_small : poleTolerance D P ≤ 1/4
  pole_small : 2*(D : ℝ)*v ≤ 4*(1/100 : ℝ)
  pole_sum : 2 + ((D : ℝ)+1)*(2*(2*(D : ℝ)*v)) ≤ 9/4
  pole_margin : 2 + (D : ℝ)*(2*(D : ℝ)*v) + (2*(D : ℝ)*v) +
    (2*v*poleTolerance D P + 2*(D : ℝ)*ζ) + w₁ < 3
  pole_lip : (D : ℝ)*(D : ℝ)*v < 1
  pole_error : 3*poleTolerance D P + (D : ℝ)*(2*v*poleTolerance D P + 2*(D : ℝ)*ζ+w₁)
    ≤ seedPoleError D P
  pole_total : ((D : ℝ)+1)*((P : ℝ)+3)^D*(2*seedPoleError D P/(1-(D : ℝ)*(D : ℝ)*v))
    < 1/16
  reg_index : (D : ℝ)*v/2 ≤ 1/100
  reg_sum : ((D : ℝ)+1)*((D : ℝ)*v/2) ≤ 1/4
  reg_width : w₂ < 1
  reg_width_sum : ((D : ℝ)+1)*w₂ ≤ 1/4
  reg_contrast : ((D : ℝ)+1)*v*(2+3*(D : ℝ)) ≤ 1/4
  reg_total : (D : ℝ)*((Q : ℝ)+3)^(D+1)*(seedRegularFactor D v (poleTolerance D P)*w₂)
    < 1/16

/-- A single explicit small-contrast choice satisfies the low-index margins,
the pole perturbation bounds, the regular slope budget, and both cover costs. -/
theorem seed_numeric_bounds {D P Q : ℕ} {v ζ w₁ w₂ : ℝ}
    (hD : 2 ≤ D) (hv : 0 ≤ v) (hvsmall : v ≤ 1/(1000*((D : ℝ)+1)^3))
    (hζ : ζ ≤ poleTolerance D P) (hw₁ : w₁ ≤ poleTolerance D P)
    (hw₂ : ((Q : ℝ)+3)^(D+1)*w₂ < seedRegularBudget D P v) :
    SeedNumericBounds D P Q v ζ w₁ w₂ := by
  let d : ℝ := D
  let N : ℝ := d+1
  let K : ℝ := poleCost D
  let τ : ℝ := poleTolerance D P
  let b : ℝ := ((P : ℝ)+3)^D
  let b' : ℝ := ((Q : ℝ)+3)^(D+1)
  let e : ℝ := seedPoleError D P
  let f : ℝ := seedRegularFactor D v τ
  have hd : 2 ≤ d := by
    change (2 : ℝ) ≤ (D : ℝ)
    exact_mod_cast hD
  have hd₀ : 0 ≤ d := by linarith only [hd]
  have hN : 1 ≤ N := by dsimp [N]; linarith only [hd]
  have hN₀ : 0 < N := by linarith only [hN]
  have hNd : d ≤ N := by dsimp [N]; linarith
  have hK : 1 ≤ K := by
    change 1 ≤ 4+d+2*d^2
    linarith only [hd₀, sq_nonneg d]
  have hb : 1 ≤ b := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) P])
  have hb' : 1 ≤ b' := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) Q])
  have hτ : 0 < τ := poleTolerance_pos D P
  have hf : 0 < f := seedRegularFactor_pos D P hv
  have hKpos : 0 < K := by linarith only [hK]
  have hbpos : 0 < b := by linarith only [hb]
  have he : 0 < e := mul_pos hKpos hτ
  have hcost : N*b*e = 1/128 := by
    change N*b*(K*(1/(128*N*K*b))) = 1/128
    field_simp [hN₀.ne', hKpos.ne', hbpos.ne']
  have hdenom : 128*N ≤ 128*N*K*b := by
    calc
      _ = 128*N*1*1 := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left hK (by positivity)) hb zero_le_one (by positivity)
  have hτbound : τ ≤ 1/(128*N) := one_div_le_one_div_of_le (by positivity) hdenom
  have hNτ : N*τ ≤ 1/128 := by
    have h := (le_div_iff₀ (show 0 < 128*N by positivity)).mp hτbound
    linarith only [h]
  have hdτ : d*τ ≤ 1/128 :=
    (mul_le_mul_of_nonneg_right hNd hτ.le).trans hNτ
  have hτ' : τ ≤ 1/128 := (le_mul_of_one_le_left hτ.le hN).trans hNτ
  change v ≤ 1/(1000*N^3) at hvsmall
  have hvN3 : v*N^3 ≤ 1/1000 := by
    have h := (le_div_iff₀ (show 0 < 1000*N^3 by positivity)).mp hvsmall
    linarith only [h]
  have hvN2 : N^2*v ≤ 1/1000 := by
    have hpow : N^2 ≤ N^3 := by
      nlinarith only [mul_nonneg (sq_nonneg N) (sub_nonneg.mpr hN)]
    have h := mul_le_mul_of_nonneg_right hpow hv
    linarith only [h, hvN3]
  have hNv : N*v ≤ 1/1000 := by
    have h := mul_le_mul_of_nonneg_right hN (mul_nonneg hN₀.le hv)
    linarith only [h, hvN2]
  have hv' : v ≤ 1/1000 := (le_mul_of_one_le_left hv hN).trans hNv
  have hNdv : N*d*v ≤ 1/1000 := by
    have h := mul_le_mul_of_nonneg_left hNd (mul_nonneg hN₀.le hv)
    linarith only [h, hvN2]
  have hdv : d*v ≤ 1/1000 := (mul_le_mul_of_nonneg_right hNd hv).trans hNv
  have hddv : d*d*v ≤ 1/1000 := by
    have h := mul_le_mul_of_nonneg_right hNd (mul_nonneg hd₀ hv)
    linarith only [h, hNdv]
  have hζ' := mul_le_mul_of_nonneg_left hζ (show 0 ≤ 2*d by positivity)
  have hvτ := mul_le_mul_of_nonneg_right (show 2*v ≤ 1 by linarith only [hv']) hτ.le
  have hτv := mul_le_mul_of_nonneg_right (show 2*d*v ≤ 1 by linarith only [hdv]) hτ.le
  have heRaw := mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left hζ' (2*v*τ)) hw₁) hd₀
  have heBound : 3*τ+d*(2*v*τ+2*d*ζ+w₁) ≤ e := by
    change 3*τ+d*(2*v*τ+2*d*ζ+w₁) ≤ (4+d+2*d^2)*τ
    linarith only [heRaw, hτv, hτ.le]
  have hPoleLength : N*b*(2*e/(1-d*d*v)) < 1/16 := by
    have hden : 1/2 ≤ 1-d*d*v := by linarith only [hddv]
    have hden₀ : 0 < 1-d*d*v := by linarith only [hden]
    have hper : 2*e/(1-d*d*v) ≤ 4*e := by
      apply (div_le_iff₀ hden₀).2
      have hm := mul_le_mul_of_nonneg_left hden (show 0 ≤ 4*e by positivity)
      linarith only [hm]
    calc
      _ ≤ N*b*(4*e) := mul_le_mul_of_nonneg_left hper (by positivity)
      _ = 1/32 := by linear_combination 4*hcost
      _ < 1/16 := by norm_num
  change b'*w₂ < min (1/(4*N)) (1/(16*d*f)) at hw₂
  have hwFirst := hw₂.trans_le (min_le_left _ _)
  have hWidth : w₂ < 1/(4*N) := by
    by_cases hp : 0 ≤ w₂
    · exact (le_mul_of_one_le_left hp hb').trans_lt hwFirst
    · exact (lt_of_not_ge hp).trans (by positivity)
  have hWidthSum : N*w₂ ≤ 1/4 := by
    have hm := (lt_div_iff₀ (show 0 < 4*N by positivity)).mp hWidth
    linarith only [hm]
  have hRegLength : d*b'*(f*w₂) < 1/16 := by
    have hm := (lt_div_iff₀ (show 0 < 16*d*f by positivity)).mp
      (hw₂.trans_le (min_le_right _ _))
    linarith only [hm]
  refine ⟨hτ, by linarith only [hτ'], ?_, ?_, ?_, ?_, heBound, hPoleLength, ?_, ?_, ?_,
    hWidthSum, ?_, hRegLength⟩
  · change 2*d*v ≤ _
    linarith only [hdv]
  · change 2+N*(2*(2*d*v)) ≤ _
    linarith only [hNdv]
  · change 2+d*(2*d*v)+(2*d*v)+(2*v*τ+2*d*ζ)+w₁ < _
    linarith only [hNdv, hζ', hvτ, hτ', hdτ, hw₁]
  · change d*d*v < _
    linarith only [hddv]
  · change d*v/2 ≤ _
    linarith only [hdv]
  · change N*(d*v/2) ≤ _
    linarith only [hNdv]
  · have h := mul_le_mul_of_nonneg_left hN (show 0 ≤ (4 : ℝ) by norm_num)
    have hfour : 1/(4*N) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith only [h])
    linarith only [hWidth, hfour]
  · change N*v*(2+3*d) ≤ _
    linarith only [hNv, hNdv]

end

end MaxwellND
