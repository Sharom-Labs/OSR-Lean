module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules032To079WithSinOrCosOfFunctionOrReciprocal
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rewrite trigonometric denominators using the double angle -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The denominator doubles exactly where the source has a value. -/
def rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewritingWithoutSelectionTests : CalculusRule := { rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting with
  id := "integration.rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewritingWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:71"
  conditions := [] }

theorem rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewritingWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    let r := rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewritingWithoutSelectionTests
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewritingWithoutSelectionTests, rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting] at hF ⊢
  read_rule at hF ⊢
  simp only [assignmentWithIntegrals, exprValue, evalWithPowers, Expr.closed, String.reduceEq, ite_true,
    Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Int.reduceNeg,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, zpow_neg_one]
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have h₁ : I.cos (2 * d + 2 * e * x) = 1 - 2 * I.sin (d + e * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h₂ := L.fn.sq (d + e * x)
  have hs : 2 * a + b + c + (b + -1 * c) * I.cos (2 * d + 2 * e * x) =
      2 * (a + b * I.cos (d + e * x) ^ 2 + c * I.sin (d + e * x) ^ 2) := by
    rw [h₁]
    linear_combination (-2 * b) * h₂
  refine ⟨⟨hF.1, hs.symm ▸ mul_ne_zero two_ne_zero hF.2⟩, ?_⟩
  rw [hs, mul_inv]
  ring

theorem rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewritingWithoutSelectionTests_holds_real : rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewritingWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewritingWithoutSelectionTests_holds_complex : rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewritingWithoutSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.complex

def rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewritingWithoutSelectionTests : CalculusRule := { rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting with
  id := "integration.rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewritingWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:72"
  conditions := [] }

theorem rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewritingWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewritingWithoutSelectionTests.conditions rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewritingWithoutSelectionTests.body rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewritingWithoutSelectionTests.result
      rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewritingWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewritingWithoutSelectionTests, rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "b" = b, env "c" = c at *
  have h1 : I.cos (2 * d + 2 * e * x) = 1 - 2 * I.sin (d + e * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h2 := L.fn.sq (d + e * x)
  obtain ⟨⟨hm, hs⟩, hF⟩ := hF
  have C0 := L.fn.sec_ne _ hs
  simp only [L.fn.sec_eq, L.fn.tan_eq] at hF ⊢
  have h3 : b + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) ^ 2 = (b + c + (b - c) * I.cos (2 * d + 2 * e * x)) * 2⁻¹ * ((I.cos (d + e * x))⁻¹) ^ 2 := by
    rw [h1]
    field_simp
    linear_combination (2 * b) * h2
  rw [h3] at hF ⊢
  have h4 : b + c + (b - c) * I.cos (2 * d + 2 * e * x) ≠ 0 := by
    intro h
    simp [h] at hF
  generalize b + c + (b - c) * I.cos (2 * d + 2 * e * x) = u at *
  refine ⟨⟨hm, h4⟩, ?_⟩
  generalize I.cos (d + e * x) = t at *
  field_simp

theorem rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewritingWithoutSelectionTests_holds_real : rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewritingWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewritingWithoutSelectionTests_holds_complex : rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewritingWithoutSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.complex

def rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewritingWithoutSelectionTests : CalculusRule := { rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting with
  id := "integration.rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewritingWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:73"
  conditions := [] }

theorem rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewritingWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewritingWithoutSelectionTests.conditions rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewritingWithoutSelectionTests.body rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewritingWithoutSelectionTests.result
      rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewritingWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewritingWithoutSelectionTests, rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "b" = b, env "a" = a, env "c" = c at *
  have h1 : I.cos (2 * d + 2 * e * x) = 1 - 2 * I.sin (d + e * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h2 := L.fn.sq (d + e * x)
  obtain ⟨⟨hm, hs⟩, hF⟩ := hF
  have C0 := L.fn.sec_ne _ hs
  simp only [L.fn.sec_eq, L.fn.tan_eq] at hF ⊢
  have h3 : b + a * (I.cos (d + e * x))⁻¹ ^ 2 + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) ^ 2 = (2 * a + b + c + (b - c) * I.cos (2 * d + 2 * e * x)) * 2⁻¹ * ((I.cos (d + e * x))⁻¹) ^ 2 := by
    rw [h1]
    field_simp
    linear_combination (2 * b) * h2
  rw [h3] at hF ⊢
  have h4 : 2 * a + b + c + (b - c) * I.cos (2 * d + 2 * e * x) ≠ 0 := by
    intro h
    simp [h] at hF
  generalize 2 * a + b + c + (b - c) * I.cos (2 * d + 2 * e * x) = u at *
  refine ⟨⟨hm, h4⟩, ?_⟩
  generalize I.cos (d + e * x) = t at *
  field_simp

theorem rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewritingWithoutSelectionTests_holds_real : rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewritingWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewritingWithoutSelectionTests_holds_complex : rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewritingWithoutSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.complex

def rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewritingWithoutSelectionTests : CalculusRule := { rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting with
  id := "integration.rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewritingWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:74"
  conditions := [] }

theorem rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewritingWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewritingWithoutSelectionTests.conditions rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewritingWithoutSelectionTests.body rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewritingWithoutSelectionTests.result
      rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewritingWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewritingWithoutSelectionTests, rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "c" = c, env "b" = b at *
  have h1 : I.cos (2 * d + 2 * e * x) = 1 - 2 * I.sin (d + e * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h2 := L.fn.sq (d + e * x)
  obtain ⟨⟨hm, hs⟩, hF⟩ := hF
  have C0 := L.fn.csc_ne _ hs
  simp only [L.fn.csc_eq, L.fn.cot_eq] at hF ⊢
  have h3 : c + b * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) ^ 2 = (b + c + (b - c) * I.cos (2 * d + 2 * e * x)) * 2⁻¹ * ((I.sin (d + e * x))⁻¹) ^ 2 := by
    rw [h1]
    field_simp
    linear_combination (2 * b) * h2
  rw [h3] at hF ⊢
  have h4 : b + c + (b - c) * I.cos (2 * d + 2 * e * x) ≠ 0 := by
    intro h
    simp [h] at hF
  generalize b + c + (b - c) * I.cos (2 * d + 2 * e * x) = u at *
  refine ⟨⟨hm, h4⟩, ?_⟩
  generalize I.sin (d + e * x) = t at *
  field_simp

theorem rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewritingWithoutSelectionTests_holds_real : rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewritingWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewritingWithoutSelectionTests_holds_complex : rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewritingWithoutSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.complex

def rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewritingWithoutSelectionTests : CalculusRule := { rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting with
  id := "integration.rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewritingWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:75"
  conditions := [] }

theorem rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewritingWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewritingWithoutSelectionTests.conditions rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewritingWithoutSelectionTests.body rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewritingWithoutSelectionTests.result
      rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewritingWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewritingWithoutSelectionTests, rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "c" = c, env "b" = b, env "a" = a at *
  have h1 : I.cos (2 * d + 2 * e * x) = 1 - 2 * I.sin (d + e * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h2 := L.fn.sq (d + e * x)
  obtain ⟨⟨hm, hs⟩, hF⟩ := hF
  have C0 := L.fn.csc_ne _ hs
  simp only [L.fn.csc_eq, L.fn.cot_eq] at hF ⊢
  have h3 : c + b * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) ^ 2 + a * (I.sin (d + e * x))⁻¹ ^ 2 = (2 * a + b + c + (b - c) * I.cos (2 * d + 2 * e * x)) * 2⁻¹ * ((I.sin (d + e * x))⁻¹) ^ 2 := by
    rw [h1]
    field_simp
    linear_combination (2 * b) * h2
  rw [h3] at hF ⊢
  have h4 : 2 * a + b + c + (b - c) * I.cos (2 * d + 2 * e * x) ≠ 0 := by
    intro h
    simp [h] at hF
  generalize 2 * a + b + c + (b - c) * I.cos (2 * d + 2 * e * x) = u at *
  refine ⟨⟨hm, h4⟩, ?_⟩
  generalize I.sin (d + e * x) = t at *
  field_simp

theorem rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewritingWithoutSelectionTests_holds_real : rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewritingWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewritingWithoutSelectionTests_holds_complex : rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewritingWithoutSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
