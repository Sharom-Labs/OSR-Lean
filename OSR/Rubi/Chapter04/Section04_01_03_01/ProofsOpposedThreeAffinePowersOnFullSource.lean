module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules026To046WithPowersOfLinearInSinOrCos
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule
import OSR.Toolkit.UndefinedSubstitutionResult

@[expose] public section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the literal substitutions and restore only the selectors printed in Rubi. -/
def threeAffineTrigWritten (r : CalculusRule) : CalculusRule :=
  { r with id := r.id ++ "AsPrinted", conditions := r.conditions.take 2 }

private noncomputable def negativeAffineSample (phase : ℝ) (v : String) : ℝ :=
  if v = "e" then phase else if v = "a" ∨ v = "b" ∨ v = "c" then -1
  else if v = "m" ∨ v = "n" ∨ v = "p" ∨ v = "B" then 0 else 1

private theorem negative_affine_pair_near {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 = 0) :
    ∀ᶠ v in 𝓝 0, -1 + -1 * g v ≠ 0 ∧ -1 + g v ≠ 0 := by
  have h := hg.continuousAt.eventually (Ioo_mem_nhds
    (show (-1 : ℝ) < g 0 by rw [h0]; norm_num) (show g 0 < (1 : ℝ) by rw [h0]; norm_num))
  filter_upwards [h] with v hv
  exact ⟨(show -1 + -1 * g v < 0 by linarith [hv.1]).ne,
    (show -1 + g v < 0 by linarith [hv.2]).ne⟩

def rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAsPrinted : CalculusRule := threeAffineTrigWritten rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitution

/-- Negative affine bases are allowed by the printed tests and by order zero, but their written square roots have no real value. -/
theorem rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAsPrinted_not_holds_real : ¬ rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAsPrinted.HoldsForAllExponents .real := by
  refine CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real ?_
  intro h
  refine not_holdsOnDomain_of_substitution_result_undefined (r := rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAsPrinted) rfl
    (by simp [rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAsPrinted, threeAffineTrigWritten, rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitution]) (negativeAffineSample 0) (0 : ℝ) ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAsPrinted, threeAffineTrigWritten, rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitution,
      List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
      norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        PowerExtension.real, negativeAffineSample, intValue?_eq_some_iff, Real.rpow_natCast]
  · filter_upwards [negative_affine_pair_near (g := Real.sin) (Real.continuous_sin) (by norm_num [Real.sin_zero])] with v hv
    norm_num [rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAsPrinted, threeAffineTrigWritten, rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitution,
      negativeAffineSample, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      PowerExtension.real, Function.update, RealPowerIsDefined, intValue?_eq_some_iff] at hv ⊢
    exact ⟨Or.inr ⟨hv.1, ⟨0, by norm_num⟩⟩, Or.inr ⟨hv.2, ⟨0, by norm_num⟩⟩⟩
  · intro Φ
    norm_num [rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAsPrinted, threeAffineTrigWritten, rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitution, negativeAffineSample,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, RealPowerIsDefined,
      assignmentWithSubstitutedIntegralValuesWithPowers, Function.update, Real.sin_zero, intValue?_eq_some_iff]

def rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAsPrinted : CalculusRule := threeAffineTrigWritten rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitution

/-- Negative affine bases are allowed by the printed tests and by order zero, but their written square roots have no real value. -/
theorem rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAsPrinted_not_holds_real : ¬ rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAsPrinted.HoldsForAllExponents .real := by
  refine CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real ?_
  intro h
  refine not_holdsOnDomain_of_substitution_result_undefined (r := rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAsPrinted) rfl
    (by simp [rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAsPrinted, threeAffineTrigWritten, rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitution]) (negativeAffineSample (Real.pi / 2)) (0 : ℝ) ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAsPrinted, threeAffineTrigWritten, rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitution,
      List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
      norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        PowerExtension.real, negativeAffineSample, intValue?_eq_some_iff, Real.rpow_natCast]
  · filter_upwards [negative_affine_pair_near (g := (fun v => Real.cos (Real.pi / 2 + v))) (Real.continuous_cos.comp (continuous_const.add continuous_id)) (by norm_num [Real.cos_pi_div_two])] with v hv
    norm_num [rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAsPrinted, threeAffineTrigWritten, rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitution,
      negativeAffineSample, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      PowerExtension.real, Function.update, RealPowerIsDefined, intValue?_eq_some_iff] at hv ⊢
    exact ⟨Or.inr ⟨hv.1, ⟨0, by norm_num⟩⟩, Or.inr ⟨hv.2, ⟨0, by norm_num⟩⟩⟩
  · intro Φ
    norm_num [rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAsPrinted, threeAffineTrigWritten, rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitution, negativeAffineSample,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, RealPowerIsDefined,
      assignmentWithSubstitutedIntegralValuesWithPowers, Function.update, Real.cos_pi_div_two, intValue?_eq_some_iff]

/-- Normalize the differential, without taking roots of the affine bases or shifting their orders. -/
def threeAffineTrigAbsoluteChart (r : CalculusRule) (g o : UnaryOperation) (sign : ℤ) : CalculusRule :=
  let x := .var "x"
  let w := .app2 .add (.var "e") (.app2 .mul (.var "f") x)
  let linear := fun a b => .app2 .add (.var a) (.app2 .mul (.var b) x)
  let H := .app2 .mul (.app2 .mul (.pow (linear "a" "b") (.var "m")) (.pow (linear "c" "d") (.var "n")))
    (.pow (linear "A" "B") (.var "p"))
  let T := .app1 o w
  { r with
    id := r.id ++ "WithAbsoluteJacobian"
    conditions := r.conditions.take 2 ++ [.ne (.var "f") (.int 0)]
    substs := [("I1", .app1 g w)]
    result := .app2 .mul (.app2 .mul (.app2 .mul (.int sign) (.app1 .abs T))
      (.pow (.app2 .mul (.var "f") T) (.int (-1)))) (.var "I1")
    integrals := [("I1", .app2 .mul H (.pow (.app2 .root
      (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow x (.int 2)))) (.int 2)) (.int (-1))))] }

private theorem opposite_affine_trig_jacobian {a b c d y t : ℝ}
    (h₀ : b * c + a * d = 0) (h₁ : a ^ 2 + -1 * b ^ 2 = 0)
    (h₂ : y ^ 2 + t ^ 2 = 1) (hA : a + b * y ≠ 0) (hC : c + d * y ≠ 0) : t ≠ 0 := by
  have ha : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by rw [ha] at h₁; nlinarith
    exact hA (by simp [ha, hb])
  have hbd : b * d = -(a * c) := mul_left_cancel₀ ha (by linear_combination b * h₀ + c * h₁)
  intro ht
  apply mul_ne_zero hA hC
  linear_combination y * h₀ + y ^ 2 * hbd - a * c * h₂ + a * c * (t * ht)

def rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionWithAbsoluteJacobian : CalculusRule :=
  threeAffineTrigAbsoluteChart rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitution .sin .cos (1)

theorem rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionWithAbsoluteJacobian_holds_real : rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionWithAbsoluteJacobian.HoldsForAllExponents .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 2) rfl))
    refine ⟨fun σ => (σ * (env "f")⁻¹), fun v => Real.sin (env "e" + env "f" * v), fun v hF => ?_⟩
    dsimp only [rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionWithAbsoluteJacobian, threeAffineTrigAbsoluteChart, rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have h₀ : env "b" * env "c" + env "a" * env "d" = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
    have h₁ : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
    have hD : HasStrictDerivAt (fun w => Real.sin (env "e" + env "f" * w)) (Real.cos (env "e" + env "f" * v) *
      env "f") v :=
      ((Real.hasStrictDerivAt_sin _).comp v (((hasStrictDerivAt_id v).const_mul (env "f")).const_add
        (env "e"))).congr_deriv
        (by simp)
    obtain ⟨⟨k₁, k₂⟩, k₃⟩ := hF
    have ht := opposite_affine_trig_jacobian h₀ h₁ (Real.sin_sq_add_cos_sq _)
      (k₁.elim (fun h => h.ne') fun h => h.1) (k₂.elim (fun h => h.ne') fun h => h.1)
    have hsq : 1 + -1 * (Real.sin (env "e" + env "f" * v)) ^ 2 = (Real.cos (env "e" + env "f" * v)) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (env "e" + env "f" * v)]
    have hn := (abs_pos.mpr ht).ne'
    refine ⟨ht, fun E hE hx => ?_, ?_, _, hD, ?_, ?_⟩
    · rw [hx, hE "e" (by decide) (by decide), hE "f" (by decide) (by decide)]
      refine ⟨⟨by exact ⟨⟨trivial, trivial, trivial⟩, trivial⟩, mul_ne_zero hf₀ ht⟩, ?_⟩
      change |Real.cos (env "e" + env "f" * v)| * (env "f" * Real.cos (env "e" + env "f" * v))⁻¹ = _
      simp only [mul_inv_rev, neg_one_mul, one_mul]
      ring
    · rw [hsq, Real.sqrt_sq_eq_abs]
      exact ⟨⟨⟨k₁, k₂⟩, k₃⟩, sq_nonneg _, hn⟩
    · exact mul_ne_zero (ht) hf₀
    · rw [hsq, Real.sqrt_sq_eq_abs]
      field_simp

def rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionWithAbsoluteJacobian : CalculusRule :=
  threeAffineTrigAbsoluteChart rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitution .cos .sin (-1)

theorem rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionWithAbsoluteJacobian_holds_real : rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionWithAbsoluteJacobian.HoldsForAllExponents .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .sin (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 2) rfl))
    refine ⟨fun σ => (-σ * (env "f")⁻¹), fun v => Real.cos (env "e" + env "f" * v), fun v hF => ?_⟩
    dsimp only [rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionWithAbsoluteJacobian, threeAffineTrigAbsoluteChart, rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have h₀ : env "b" * env "c" + env "a" * env "d" = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
    have h₁ : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
    have hD : HasStrictDerivAt (fun w => Real.cos (env "e" + env "f" * w)) (-Real.sin (env "e" + env
      "f" * v) * env "f") v :=
      ((Real.hasStrictDerivAt_cos _).comp v (((hasStrictDerivAt_id v).const_mul (env "f")).const_add
        (env "e"))).congr_deriv
        (by simp)
    obtain ⟨⟨k₁, k₂⟩, k₃⟩ := hF
    have ht := opposite_affine_trig_jacobian h₀ h₁ (by rw [add_comm]; exact Real.sin_sq_add_cos_sq _)
      (k₁.elim (fun h => h.ne') fun h => h.1) (k₂.elim (fun h => h.ne') fun h => h.1)
    have hsq : 1 + -1 * (Real.cos (env "e" + env "f" * v)) ^ 2 = (Real.sin (env "e" + env "f" * v)) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (env "e" + env "f" * v)]
    have hn := (abs_pos.mpr ht).ne'
    refine ⟨ht, fun E hE hx => ?_, ?_, _, hD, ?_, ?_⟩
    · rw [hx, hE "e" (by decide) (by decide), hE "f" (by decide) (by decide)]
      refine ⟨⟨by exact ⟨⟨trivial, trivial, trivial⟩, trivial⟩, mul_ne_zero hf₀ ht⟩, ?_⟩
      change (-1 : ℝ) * |Real.sin (env "e" + env "f" * v)| * (env "f" * Real.sin (env "e" + env "f" * v))⁻¹ = _
      simp only [mul_inv_rev, neg_one_mul, one_mul]
      ring
    · rw [hsq, Real.sqrt_sq_eq_abs]
      exact ⟨⟨⟨k₁, k₂⟩, k₃⟩, sq_nonneg _, hn⟩
    · exact mul_ne_zero (neg_ne_zero.mpr ht) hf₀
    · rw [hsq, Real.sqrt_sq_eq_abs]
      field_simp

/-- At zero slope the integrand is constant wherever it is defined. -/
def threeAffineTrigStationary (r : CalculusRule) : CalculusRule :=
  { r with
    id := r.id ++ "AtZeroSlope"
    shape := .antideriv
    conditions := [.eq (.var "f") (.int 0)]
    result := .app2 .mul (.var "x") r.body
    integrals := []
    substs := [] }

def rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAtZeroSlope : CalculusRule := threeAffineTrigStationary rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitution

theorem rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAtZeroSlope_holds_real :
    rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAtZeroSlope.HoldsForAllExponents .real := by
  apply holds_constant_body_primitive (r := rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAtZeroSlope) rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v t
    have hf : env "f" = 0 := by
      simpa [evalWithPowers] using (hc _ List.mem_cons_self).2.2
    simp [rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAtZeroSlope, threeAffineTrigStationary, rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitution, evalWithPowers, Function.update, hf]
  · intros; rfl

def rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAtZeroSlope : CalculusRule := threeAffineTrigStationary rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitution

theorem rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAtZeroSlope_holds_real :
    rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAtZeroSlope.HoldsForAllExponents .real := by
  apply holds_constant_body_primitive (r := rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAtZeroSlope) rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v t
    have hf : env "f" = 0 := by
      simpa [evalWithPowers] using (hc _ List.mem_cons_self).2.2
    simp [rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAtZeroSlope, threeAffineTrigStationary, rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitution, evalWithPowers, Function.update, hf]
  · intros; rfl

end OSR.Rubi
