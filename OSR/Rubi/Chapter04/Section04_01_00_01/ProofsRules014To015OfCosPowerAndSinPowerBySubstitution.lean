module

public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedRules014To015
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionValues

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem trig_ratio_rpow {a b c s f k m σ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : f ≠ 0) (hk : k ≠ 0) (hσ : σ * σ = 1) (hsc : s ^ 2 + c ^ 2 = 1)
    (hU : 0 < a*s) (hV : 0 < b*c) :
    let U := a*s
    let V := b*c
    let Y := U ^ k⁻¹ * (V ^ k⁻¹)⁻¹
    let D := a^2 + b^2 * Y ^ (2*k)
    let dy := k⁻¹ * U ^ (k⁻¹ + -1) * (a * (σ*c*f)) * (V ^ k⁻¹)⁻¹ +
      U ^ k⁻¹ * (-1 * (V ^ k⁻¹) ^ (-2 : ℤ) * (k⁻¹ * V ^ (k⁻¹ + -1) * (b * ((-σ*s)*f))))
    D ≠ 0 ∧ dy ≠ 0 ∧ σ*k*a*b*f⁻¹ * (Y ^ (k*(m+1)+ -1) * D⁻¹ * dy) = U^m * V^(-m) := by
  intro U V Y D dy
  have hu : U ≠ 0 := hU.ne'
  have hv : V ≠ 0 := hV.ne'
  have hc : c ≠ 0 := right_ne_zero_of_mul hv
  have hs : s ≠ 0 := right_ne_zero_of_mul hu
  have hY : 0 < Y := mul_pos (Real.rpow_pos_of_pos hU _) (inv_pos.2 (Real.rpow_pos_of_pos hV _))
  have hYeq : Y = (U * V⁻¹) ^ k⁻¹ := by
    dsimp [Y]
    rw [Real.mul_rpow hU.le (inv_nonneg.2 hV.le), Real.inv_rpow hV.le]
  have hUV : 0 < U * V⁻¹ := mul_pos hU (inv_pos.2 hV)
  have hD : D = a^2 * b^2 * (V^2)⁻¹ := by
    dsimp [D]
    rw [hYeq, ← Real.rpow_mul hUV.le, show k⁻¹ * (2*k) = 2 by field_simp,
      Real.rpow_two, mul_pow, inv_pow]
    dsimp [U, V]
    field_simp [hc, hb]
    simpa [add_comm] using hsc
  have hdy : dy = (σ*f*a*b*k⁻¹) * Y * (U*V)⁻¹ := by
    dsimp [dy]
    rw [Real.rpow_add hU, Real.rpow_add hV, Real.rpow_neg_one, Real.rpow_neg_one, zpow_neg, zpow_ofNat]
    have hq := (Real.rpow_pos_of_pos hV k⁻¹).ne'
    dsimp [Y, U, V] at hq ⊢
    generalize (a*s) ^ k⁻¹ = A, (b*c) ^ k⁻¹ = B at hq ⊢
    field_simp [ha, hb, hc, hs, hq, hk]
    linear_combination A * σ * hsc
  refine ⟨by rw [hD]; positivity, ?_, ?_⟩
  · rw [hdy]
    have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hσ0 hf) ha) hb)
      (inv_ne_zero hk)) hY.ne') (inv_ne_zero (mul_ne_zero hu hv))
  · rw [hdy, hD]
    have he : Y ^ (k*(m+1)+ -1) * Y = (U*V⁻¹) ^ (m+1) := by
      conv_lhs => arg 2; rw [← Real.rpow_one Y]
      rw [← Real.rpow_add hY, show k*(m+1)+ -1 + 1 = k*(m+1) by ring,
        hYeq, ← Real.rpow_mul hUV.le, show k⁻¹ * (k * (m+1)) = m+1 by field_simp]
    rw [show V ^ (-m) = (V⁻¹)^m by rw [Real.inv_rpow hV.le, Real.rpow_neg hV.le],
      ← Real.mul_rpow hU.le (inv_nonneg.2 hV.le)]
    calc
      σ*k*a*b*f⁻¹ * (Y ^ (k*(m+1)+ -1) * (a^2*b^2*(V^2)⁻¹)⁻¹ *
          (σ*f*a*b*k⁻¹ * Y * (U*V)⁻¹)) = (Y ^ (k*(m+1)+ -1) * Y) * (V*U⁻¹) := by
            field_simp
            have hσ2 : σ ^ 2 = 1 := by simpa [pow_two] using hσ
            ring_nf
            rw [hσ2]
      _ = (U*V⁻¹)^m := by
        rw [he, Real.rpow_add hUV, Real.rpow_one]
        field_simp

/-- Instance: `a=b=f=1`, `m=1/2`, `n=-1/2`, `k(m)=2`, `e=π/4`, and `x=0`. -/
theorem rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitution_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitution.heads rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitution.heads, Heads.denominator], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  slope_values [rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitution] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [m] = k at *
  obtain ⟨hn, hm0, hm1, ⟨hkd, hk⟩, _, ha, hf, hb, _⟩ := hc
  have hm0 : 0 < m := hm0
  have hm1 : m < 1 := hm1
  have hm (j : ℤ) : m ≠ j := fun h => by
    have hj0 : 0 < j := by exact_mod_cast (h ▸ hm0 : (0 : ℝ) < (j : ℝ))
    have hj1 : j < 1 := by exact_mod_cast (h ▸ hm1 : (j : ℝ) < 1)
    omega
  have hn : n = -m := by linarith
  refine ⟨k * a * b * f⁻¹, .of_forall fun x hx => ?_⟩
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, one_mul, hkd, hk, hf, not_false_eq_true, true_and, and_true] at hx ⊢
  simp only [show (FieldInterpretation.real.withHeadInterpretation E).sin = Real.sin from rfl,
    show (FieldInterpretation.real.withHeadInterpretation E).cos = Real.cos from rfl] at hx ⊢
  change (0 < a * Real.sin (e+f*x) ∨ _) ∧ (0 < b * Real.cos (e+f*x) ∨ _) at hx
  have hU := hx.1.resolve_right fun ⟨_, j, h⟩ => hm j h
  have hV := hx.2.resolve_right fun ⟨_, j, h⟩ => hm (-j) (by push_cast; linarith [h, hn])
  have hY := mul_pos (Real.rpow_pos_of_pos hU k⁻¹) (inv_pos.2 (Real.rpow_pos_of_pos hV k⁻¹))
  have H := trig_ratio_rpow (m := m) (k := k) (σ := 1) ha hb hf hk (by norm_num) (by nlinarith [Real.sin_sq_add_cos_sq (e+f*x)]) hU hV
  refine ⟨⟨.inl hU, .inl hV, (Real.rpow_pos_of_pos hV _).ne'⟩, ⟨.inl hY, .inl hY, H.1⟩, ?_, ?_⟩
  · rw [hn]
    simpa only [one_mul, neg_one_mul, neg_mul] using H.2.2
  · simpa only [one_mul, neg_one_mul, neg_mul] using H.2.1


/-- Instance: `a=b=f=1`, `m=1/2`, `n=-1/2`, `k(m)=2`, `e=π/4`, and `x=0`. -/
theorem rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitution_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitution.heads rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitution.heads, Heads.denominator], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  slope_values [rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitution] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [m] = k at *
  obtain ⟨hn, hm0, hm1, ⟨hkd, hk⟩, _, ha, hf, hb, _⟩ := hc
  have hm0 : 0 < m := hm0
  have hm1 : m < 1 := hm1
  have hm (j : ℤ) : m ≠ j := fun h => by
    have hj0 : 0 < j := by exact_mod_cast (h ▸ hm0 : (0 : ℝ) < (j : ℝ))
    have hj1 : j < 1 := by exact_mod_cast (h ▸ hm1 : (j : ℝ) < 1)
    omega
  have hn : n = -m := by linarith
  refine ⟨-1 * k * a * b * f⁻¹, .of_forall fun x hx => ?_⟩
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, one_mul, hkd, hk, hf, not_false_eq_true, true_and, and_true] at hx ⊢
  simp only [show (FieldInterpretation.real.withHeadInterpretation E).sin = Real.sin from rfl,
    show (FieldInterpretation.real.withHeadInterpretation E).cos = Real.cos from rfl] at hx ⊢
  change (0 < a * Real.cos (e+f*x) ∨ _) ∧ (0 < b * Real.sin (e+f*x) ∨ _) at hx
  have hU := hx.1.resolve_right fun ⟨_, j, h⟩ => hm j h
  have hV := hx.2.resolve_right fun ⟨_, j, h⟩ => hm (-j) (by push_cast; linarith [h, hn])
  have hY := mul_pos (Real.rpow_pos_of_pos hU k⁻¹) (inv_pos.2 (Real.rpow_pos_of_pos hV k⁻¹))
  have H := trig_ratio_rpow (m := m) (k := k) (σ := -1) ha hb hf hk (by norm_num) (by nlinarith [Real.sin_sq_add_cos_sq (e+f*x)]) hU hV
  refine ⟨⟨.inl hU, .inl hV, (Real.rpow_pos_of_pos hV _).ne'⟩, ⟨.inl hY, .inl hY, H.1⟩, ?_, ?_⟩
  · rw [hn]
    simpa only [neg_one_mul, neg_neg, neg_mul, one_mul] using H.2.2
  · simpa only [neg_one_mul, neg_neg, neg_mul, one_mul] using H.2.1


end OSR.Rubi
