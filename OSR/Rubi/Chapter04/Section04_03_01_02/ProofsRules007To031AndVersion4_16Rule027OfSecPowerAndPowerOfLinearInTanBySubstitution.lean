module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules007To031AndVersion4_16Rule027
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionValues

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private noncomputable def realPowerSign (u m : ℝ) : ℝ := if 0 < u then 1 else Real.cos (m * Real.pi)

private theorem real_power_sign_formula {u : ℝ} (hu : u ≠ 0) (m : ℝ) :
    u ^ m = realPowerSign u m * |u| ^ m := by
  rcases lt_or_gt_of_ne hu with h | h
  · rw [realPowerSign, ite_eq_right h.not_gt, abs_of_neg h, Real.rpow_def_of_neg h,
      Real.rpow_def_of_pos (neg_pos.mpr h), Real.log_neg_eq_log, mul_comm]
  · simp [realPowerSign, h, abs_of_pos h]

private theorem real_secant_integer_split {d s b f m : ℝ} (hd : d ≠ 0) (hs : s ≠ 0)
    (hb : b ≠ 0) (hf : f ≠ 0) (j : ℤ) :
    let U := d*s
    let Q := s^2
    let K := d^(2*(j:ℝ)) * U^(2*(m * 2⁻¹ + -1*(j:ℝ))) * (b*f * Q^(m * 2⁻¹ + -1*(j:ℝ)))⁻¹
    K = realPowerSign U m * (d^2)^(m * 2⁻¹) * (b*f)⁻¹ ∧ K * (Q^(m * 2⁻¹ + -1) * (b*(Q*f))) = U^m := by
  intro U Q K
  have hU : U ≠ 0 := mul_ne_zero hd hs
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hqm : Q^(m*2⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hQ _).ne'
  have hqj : Q^j ≠ 0 := zpow_ne_zero _ hQ.ne'
  have hshift : 2*(m * 2⁻¹ + -1*(j:ℝ)) = m - ((2*j : ℤ) : ℝ) := by push_cast; ring
  have hqshift : m * 2⁻¹ + -1*(j:ℝ) = m * 2⁻¹ - (j:ℝ) := by ring
  have hds : U^(2*j : ℤ) = d^(2*j : ℤ) * Q^j := by
    rw [zpow_mul U 2 j, zpow_mul d 2 j]
    simp only [zpow_ofNat, U, Q, mul_pow, mul_zpow]
  have hK : K = U^m * (Q^(m*2⁻¹))⁻¹ * (b*f)⁻¹ := by
    dsimp only [K]
    rw [hshift, hqshift, Real.rpow_sub_intCast hU, Real.rpow_sub_intCast hQ.ne',
      show (2:ℝ)*(j:ℝ) = ((2*j : ℤ):ℝ) by push_cast; ring, Real.rpow_intCast, hds]
    field_simp [zpow_ne_zero _ hd]
  constructor
  · rw [hK, real_power_sign_formula hU]
    have hm : |U|^m = (d^2)^(m*2⁻¹) * Q^(m*2⁻¹) := by
      rw [← Real.mul_rpow (sq_nonneg _) hQ.le, show d^2*Q = |U|^2 by rw [sq_abs]; dsimp [Q, U]; ring,
        ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      ring
    rw [hm]
    field_simp
  · rw [hK, Real.rpow_add hQ, Real.rpow_neg_one]
    field_simp

/-- The older tangent substitution keeps the positive quadratic intact.
Instance: `a=b=d=f=1, e=x=0, m=n=1/2, k(m/2)=0`. -/
theorem rubi04_03_01_02Version4_16Rule027SecPowerTimesPowerOfLinearInTanSubstitution_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_01_02Version4_16Rule027SecPowerTimesPowerOfLinearInTanSubstitution.heads
      rubi04_03_01_02Version4_16Rule027SecPowerTimesPowerOfLinearInTanSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_01_02Version4_16Rule027SecPowerTimesPowerOfLinearInTanSubstitution.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  slope_values [rubi04_03_01_02Version4_16Rule027SecPowerTimesPowerOfLinearInTanSubstitution] at hc ht ⊢
  simp only [pow_defined_iff_real, realWithHeads_pow, Real.rpow_neg_one, Real.rpow_two, L.fn.sec_eq, L.fn.tan_eq,
    show (FieldInterpretation.real.withHeadInterpretation E).sin = Real.sin from rfl,
    show (FieldInterpretation.real.withHeadInterpretation E).cos = Real.cos from rfl] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [m*2⁻¹] = k at *
  obtain ⟨_, _, ⟨hk, j, rfl⟩, hd, hf, _, _, hb, _⟩ := hc
  let U := fun v => d * (Real.cos (e+f*v))⁻¹
  have hct : Real.cos (e+f*t) ≠ 0 := L.fn.tan_ne _ ht.2.1
  have hUt : U t ≠ 0 := mul_ne_zero hd (inv_ne_zero hct)
  have hh : ContinuousAt U t := by
    exact continuousAt_const.mul ((Real.continuous_cos.continuousAt.comp
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).inv₀ hct)
  have hcU : ∀ᶠ v in 𝓝 t, realPowerSign (U v) m = realPowerSign (U t) m := by
    rcases lt_or_gt_of_ne hUt with h | h
    · filter_upwards [hh.eventually_lt continuousAt_const h] with v hv
      simp [realPowerSign, h.not_gt, hv.not_gt]
    · filter_upwards [continuousAt_const.eventually_lt hh h] with v hv
      simp [realPowerSign, h, hv]
  refine ⟨realPowerSign (U t) m * (d^2)^(m*2⁻¹) * (b*f)⁻¹, hcU.mono fun x hU hx => ?_⟩
  have hcx : Real.cos (e+f*x) ≠ 0 := L.fn.tan_ne _ hx.2.1
  let S := (Real.cos (e+f*x))⁻¹
  let T := Real.sin (e+f*x) * S
  have hs : S ≠ 0 := inv_ne_zero hcx
  have hq : 0 < S^2 := by positivity
  have hTS : 1 + T^2 = S^2 := by
    dsimp [T, S]
    field_simp
    linarith [Real.sin_sq_add_cos_sq (e+f*x)]
  have hB : 1 + (b*T)^2 * (b^2)⁻¹ = 1 + T^2 := by field_simp
  have H := real_secant_integer_split (m := m) hd hs hb hf j
  have Hc := H.1
  change _ = realPowerSign (U x) m * _ * _ at Hc
  rw [hU] at Hc
  have hdj : 0 < d ∨ d ≠ 0 ∧ ∃ k : ℤ, 2 * (j:ℝ) = k :=
    .inr ⟨hd, 2*j, by push_cast; ring⟩
  have huj : 0 < d*S ∨ d*S ≠ 0 ∧ ∃ k : ℤ, 2 * (m*2⁻¹ + -1*(j:ℝ)) = k := by
    rcases hx.1.2 with h | ⟨hu, l, hl⟩
    · exact .inl h
    · exact .inr ⟨hu, l-2*j, by rw [hl]; push_cast; ring⟩
  change _ ∧ (_ ∧ _ ∧ (0 < 1 + (b*T)^2*(b^2)⁻¹ ∨ _)) ∧ _ at ⊢
  rw [hB, hTS]
  refine ⟨⟨hx.2.1, FunctionHasDerivativeAt.tan L.fn hx.2.1 rfl⟩, ⟨hx.2.2, pow_ne_zero 2 hb, .inl hq⟩,
    ⟨⟨⟨hk, hdj⟩, hx.1.1, hk, huj⟩,
      ⟨hx.1.1, hk, .inl hq⟩, mul_ne_zero (mul_ne_zero hb hf) (Real.rpow_pos_of_pos hq _).ne'⟩,
    Hc, ?_, mul_ne_zero hb (mul_ne_zero hq.ne' hf)⟩
  convert congrArg (fun z : ℝ => z * (a+b*T)^n) H.2 using 1; ring

end OSR.Rubi
