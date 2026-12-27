module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules027To050OfXPowerTimesSinOrCosOfBinomial
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: rules that split into two integrals -/

namespace OSR.Rubi
section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The addition formula proves `rubi04_01_12Rule027SinOfBinomialOverXExpansion`. -/
theorem rubi04_01_12Rule027SinOfBinomialOverXExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜)
    (hadd : ∀ a b : 𝕜, I.sin (a + b) = I.sin a * I.cos b + I.cos a * I.sin b) :
    ReductionHolds I "x" rubi04_01_12Rule027SinOfBinomialOverXExpansion.conditions rubi04_01_12Rule027SinOfBinomialOverXExpansion.body
      rubi04_01_12Rule027SinOfBinomialOverXExpansion.result rubi04_01_12Rule027SinOfBinomialOverXExpansion.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule027SinOfBinomialOverXExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simpa [rubi04_01_12Rule027SinOfBinomialOverXExpansion, Defined, eval, Toolkit.toInt_neg_one] using hw
  · exact Eventually.of_forall fun _ => by simp [rubi04_01_12Rule027SinOfBinomialOverXExpansion, Defined]
  · simp only [rubi04_01_12Rule027SinOfBinomialOverXExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule027SinOfBinomialOverXExpansion.integrals.map (·.1)) Φ "x" w)
        rubi04_01_12Rule027SinOfBinomialOverXExpansion.result) =
        fun w => I.sin (env "c") * Φ "I1" w + I.cos (env "c") * Φ "I2" w := by
      funext w
      simp [rubi04_01_12Rule027SinOfBinomialOverXExpansion, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi04_01_12Rule027SinOfBinomialOverXExpansion, eval, Toolkit.toInt_neg_one, hadd]
    ring

theorem rubi04_01_12Rule027SinOfBinomialOverXExpansion_holds_real_integer_exponents : rubi04_01_12Rule027SinOfBinomialOverXExpansion.Holds .real :=
  rubi04_01_12Rule027SinOfBinomialOverXExpansion_holds_of_laws_integer_exponents FieldInterpretation.real Real.sin_add

theorem rubi04_01_12Rule027SinOfBinomialOverXExpansion_holds_complex_integer_exponents : rubi04_01_12Rule027SinOfBinomialOverXExpansion.Holds .complex :=
  rubi04_01_12Rule027SinOfBinomialOverXExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.sin_add

/-- The addition formula proves `rubi04_01_12Rule028CosOfBinomialOverXExpansion`. -/
theorem rubi04_01_12Rule028CosOfBinomialOverXExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜)
    (hadd : ∀ a b : 𝕜, I.cos (a + b) = I.cos a * I.cos b - I.sin a * I.sin b) :
    ReductionHolds I "x" rubi04_01_12Rule028CosOfBinomialOverXExpansion.conditions rubi04_01_12Rule028CosOfBinomialOverXExpansion.body
      rubi04_01_12Rule028CosOfBinomialOverXExpansion.result rubi04_01_12Rule028CosOfBinomialOverXExpansion.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule028CosOfBinomialOverXExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simpa [rubi04_01_12Rule028CosOfBinomialOverXExpansion, Defined, eval, Toolkit.toInt_neg_one] using hw
  · exact Eventually.of_forall fun _ => by simp [rubi04_01_12Rule028CosOfBinomialOverXExpansion, Defined]
  · simp only [rubi04_01_12Rule028CosOfBinomialOverXExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule028CosOfBinomialOverXExpansion.integrals.map (·.1)) Φ "x" w)
        rubi04_01_12Rule028CosOfBinomialOverXExpansion.result) =
        fun w => I.cos (env "c") * Φ "I1" w + -1 * I.sin (env "c") * Φ "I2" w := by
      funext w
      simp [rubi04_01_12Rule028CosOfBinomialOverXExpansion, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp only [rubi04_01_12Rule028CosOfBinomialOverXExpansion, eval, FieldInterpretation.toInt?_cast, Function.update_self,
      Function.update_apply]
    simp [hadd]
    ring

theorem rubi04_01_12Rule028CosOfBinomialOverXExpansion_holds_real_integer_exponents : rubi04_01_12Rule028CosOfBinomialOverXExpansion.Holds .real :=
  rubi04_01_12Rule028CosOfBinomialOverXExpansion_holds_of_laws_integer_exponents FieldInterpretation.real Real.cos_add

theorem rubi04_01_12Rule028CosOfBinomialOverXExpansion_holds_complex_integer_exponents : rubi04_01_12Rule028CosOfBinomialOverXExpansion.Holds .complex :=
  rubi04_01_12Rule028CosOfBinomialOverXExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.cos_add

/-- The half-angle formula proves `rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion`. -/
theorem rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (h2 : (2 : 𝕜) ≠ 0)
    (hsq : ∀ a y : 𝕜, I.sin (a + y * 2⁻¹) ^ 2 = 2⁻¹ - 2⁻¹ * I.cos (2 * a + y)) :
    ReductionHolds I "x" rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion.conditions rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion.body rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion.result
      rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by
      simp [rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion, Defined, eval, Toolkit.toInt_neg_one, h2]
  · simp only [rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion.integrals.map (·.1)) Φ "x" w)
        rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion.result) = fun w => 1 * 2⁻¹ * Φ "I1" w + -1 * 1 * 2⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one, hsq]
    ring

theorem rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion_holds_real_integer_exponents : rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion.Holds .real := by
  refine rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.real two_ne_zero fun a y => ?_
  simp only [FieldInterpretation.real]
  rw [Real.sin_sq, Real.cos_sq, show 2 * (a + y * 2⁻¹) = 2 * a + y by ring]
  ring

theorem rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion_holds_complex_integer_exponents : rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion.Holds .complex := by
  refine rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex two_ne_zero fun a y => ?_
  simp only [FieldInterpretation.complex]
  rw [Complex.sin_sq, Complex.cos_sq, show 2 * (a + y * 2⁻¹) = 2 * a + y by ring]
  ring

/-- The half-angle formula proves `rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion`. -/
theorem rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (h2 : (2 : 𝕜) ≠ 0)
    (hsq : ∀ a y : 𝕜, I.cos (a + y * 2⁻¹) ^ 2 = 2⁻¹ + 2⁻¹ * I.cos (2 * a + y)) :
    ReductionHolds I "x" rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion.conditions rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion.body rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion.result
      rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by
      simp [rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion, Defined, eval, Toolkit.toInt_neg_one, h2]
  · simp only [rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion.integrals.map (·.1)) Φ "x" w)
        rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion.result) = fun w => 1 * 2⁻¹ * Φ "I1" w + 1 * 2⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one, hsq]
    ring

theorem rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion_holds_real_integer_exponents : rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion.Holds .real := by
  refine rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.real two_ne_zero fun a y => ?_
  simp only [FieldInterpretation.real]
  rw [Real.cos_sq, show 2 * (a + y * 2⁻¹) = 2 * a + y by ring]
  ring

theorem rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion_holds_complex_integer_exponents : rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion.Holds .complex := by
  refine rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex two_ne_zero fun a y => ?_
  simp only [FieldInterpretation.complex]
  rw [Complex.cos_sq, show 2 * (a + y * 2⁻¹) = 2 * a + y by ring]
  ring

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_12Rule027SinOfBinomialOverXExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule027SinOfBinomialOverXExpansion.conditions rubi04_01_12Rule027SinOfBinomialOverXExpansion.body
      rubi04_01_12Rule027SinOfBinomialOverXExpansion.result rubi04_01_12Rule027SinOfBinomialOverXExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi04_01_12Rule027SinOfBinomialOverXExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n at *
  refine ⟨by tauto, ?_⟩
  rw [L.fn.sin_add]
  ring

theorem rubi04_01_12Rule027SinOfBinomialOverXExpansion_holds_real : rubi04_01_12Rule027SinOfBinomialOverXExpansion.HoldsForAllExponents .real := rubi04_01_12Rule027SinOfBinomialOverXExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_12Rule027SinOfBinomialOverXExpansion_holds_complex : rubi04_01_12Rule027SinOfBinomialOverXExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_12Rule027SinOfBinomialOverXExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_12Rule028CosOfBinomialOverXExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule028CosOfBinomialOverXExpansion.conditions rubi04_01_12Rule028CosOfBinomialOverXExpansion.body
      rubi04_01_12Rule028CosOfBinomialOverXExpansion.result rubi04_01_12Rule028CosOfBinomialOverXExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi04_01_12Rule028CosOfBinomialOverXExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n at *
  refine ⟨by tauto, ?_⟩
  rw [L.fn.cos_add]
  ring

theorem rubi04_01_12Rule028CosOfBinomialOverXExpansion_holds_real : rubi04_01_12Rule028CosOfBinomialOverXExpansion.HoldsForAllExponents .real := rubi04_01_12Rule028CosOfBinomialOverXExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_12Rule028CosOfBinomialOverXExpansion_holds_complex : rubi04_01_12Rule028CosOfBinomialOverXExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_12Rule028CosOfBinomialOverXExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion.conditions rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion.body
      rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion.result rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  refine ⟨by tauto, ?_⟩
  rw [show 2 * a + b * P.pow x n = 2 * (a + b * P.pow x n * 2⁻¹) by ring, L.fn.cos_two]
  ring

theorem rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion_holds_real : rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion.HoldsForAllExponents .real := rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion_holds_complex : rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion.conditions rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion.body
      rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion.result rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  refine ⟨by tauto, ?_⟩
  rw [show 2 * a + b * P.pow x n = 2 * (a + b * P.pow x n * 2⁻¹) by ring, L.fn.cos_two]
  linear_combination -P.pow x m * L.fn.sq (a + b * P.pow x n * 2⁻¹)

theorem rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion_holds_real : rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion.HoldsForAllExponents .real := rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion_holds_complex : rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion_holds_of_laws InterpretationLaws.complex

end
end OSR.Rubi
