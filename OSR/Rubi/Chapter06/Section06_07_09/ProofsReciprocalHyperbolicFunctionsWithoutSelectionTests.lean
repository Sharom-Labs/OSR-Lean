module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules021To071
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Hyperbolic rewrites without Rubi’s rule selection tests. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests : CalculusRule := { rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting with
  id := "integration.rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:37"
  conditions := [] }

noncomputable def rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests.heads : List HeadSemantics := rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting.heads

theorem rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests.conditions rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests.body rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests.result rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests, rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting, List.forall_mem_nil, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  simp only [L.fn.sech_eq] at hF ⊢
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  have hx1 : I.fn .cosh (c + d * x) ≠ 0 := (L.fn.sech_ne _ H10)
  have hn1 : a * I.fn .cosh (c + d * x) + b ≠ 0 := fun h => H11 (by
    rw [show a + b * (I.fn .cosh (c + d * x))⁻¹ = (a * I.fn .cosh (c + d * x) + b)
        * (1 / I.fn .cosh (c + d
        * x)) by (generalize I.fn .cosh (c + d * x) = X1 at *; field_simp), h, zero_mul])
  have hn2 : b + a * I.fn .cosh (c + d * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨H7, L.cosh_defined _⟩, H8, H9⟩, L.cosh_defined _, hn2⟩, ?_⟩
  generalize I.fn .cosh (c + d * x) = X1 at *
  generalize I.ext.fn "F" [c + d * x] = X2 at *
  generalize P.pow (e + f * x) m = X3 at *
  generalize P.pow X2 n = X4 at *
  generalize eD1 : b + a * X1 = D1 at *
  generalize eD2 : a + b * X1⁻¹ = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests.heads rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests.heads, rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting.heads], fun E _ => rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests.heads rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests.heads, rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewriting.heads], fun E _ => rubi06_07_09Rule037LinearPowerTimesPowerOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

def rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests : CalculusRule := { rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting with
  id := "integration.rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:38"
  conditions := [] }

noncomputable def rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests.heads : List HeadSemantics := rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting.heads

theorem rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests.conditions rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests.body rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests.result rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests, rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting, List.forall_mem_nil, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  simp only [L.fn.csch_eq] at hF ⊢
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  have hx1 : I.fn .sinh (c + d * x) ≠ 0 := (L.fn.csch_ne _ H10)
  have hn1 : a * I.fn .sinh (c + d * x) + b ≠ 0 := fun h => H11 (by
    rw [show a + b * (I.fn .sinh (c + d * x))⁻¹ = (a * I.fn .sinh (c + d * x) + b)
        * (1 / I.fn .sinh (c + d
        * x)) by (generalize I.fn .sinh (c + d * x) = X1 at *; field_simp), h, zero_mul])
  have hn2 : b + a * I.fn .sinh (c + d * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨H7, L.sinh_defined _⟩, H8, H9⟩, L.sinh_defined _, hn2⟩, ?_⟩
  generalize I.fn .sinh (c + d * x) = X1 at *
  generalize I.ext.fn "F" [c + d * x] = X2 at *
  generalize P.pow (e + f * x) m = X3 at *
  generalize P.pow X2 n = X4 at *
  generalize eD1 : b + a * X1 = D1 at *
  generalize eD2 : a + b * X1⁻¹ = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests.heads rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests.heads, rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting.heads], fun E _ => rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests.heads rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests.heads, rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewriting.heads], fun E _ => rubi06_07_09Rule038LinearPowerTimesPowerOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

def rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests : CalculusRule := { rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting with
  id := "integration.rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:39"
  conditions := [] }

noncomputable def rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests.heads : List HeadSemantics := rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting.heads

theorem rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests.conditions rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests.body rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests.result rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests, rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting, List.forall_mem_nil, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "p" = p, env "a" = a, env "b" = b at *
  simp only [L.fn.sech_eq] at hF ⊢
  obtain ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, H13, H14⟩ := hF
  have hx1 : I.fn .cosh (c + d * x) ≠ 0 := (L.fn.sech_ne _ H13)
  have hn1 : a * I.fn .cosh (c + d * x) + b ≠ 0 := fun h => H14 (by
    rw [show a + b * (I.fn .cosh (c + d * x))⁻¹ = (a * I.fn .cosh (c + d * x) + b)
        * (1 / I.fn .cosh (c + d
        * x)) by (generalize I.fn .cosh (c + d * x) = X1 at *; field_simp), h, zero_mul])
  have hn2 : b + a * I.fn .cosh (c + d * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨⟨H8, L.cosh_defined _⟩, H9, H10⟩, H11, H12⟩, L.cosh_defined _, hn2⟩, ?_⟩
  generalize I.fn .cosh (c + d * x) = X1 at *
  generalize I.ext.fn "F" [c + d * x] = X2 at *
  generalize I.ext.fn "G" [c + d * x] = X3 at *
  generalize P.pow (e + f * x) m = X4 at *
  generalize P.pow X2 n = X5 at *
  generalize P.pow X3 p = X6 at *
  generalize eD1 : b + a * X1 = D1 at *
  generalize eD2 : a + b * X1⁻¹ = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests.heads rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests.heads, rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting.heads], fun E _ => rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests.heads rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests.heads, rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewriting.heads], fun E _ => rubi06_07_09Rule039LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInSechRewritingWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

def rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests : CalculusRule := { rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting with
  id := "integration.rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:40"
  conditions := [] }

noncomputable def rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests.heads : List HeadSemantics := rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting.heads

theorem rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests.conditions rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests.body rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests.result rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests, rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting, List.forall_mem_nil, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "p" = p, env "a" = a, env "b" = b at *
  simp only [L.fn.csch_eq] at hF ⊢
  obtain ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, H13, H14⟩ := hF
  have hx1 : I.fn .sinh (c + d * x) ≠ 0 := (L.fn.csch_ne _ H13)
  have hn1 : a * I.fn .sinh (c + d * x) + b ≠ 0 := fun h => H14 (by
    rw [show a + b * (I.fn .sinh (c + d * x))⁻¹ = (a * I.fn .sinh (c + d * x) + b)
        * (1 / I.fn .sinh (c + d
        * x)) by (generalize I.fn .sinh (c + d * x) = X1 at *; field_simp), h, zero_mul])
  have hn2 : b + a * I.fn .sinh (c + d * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨⟨H8, L.sinh_defined _⟩, H9, H10⟩, H11, H12⟩, L.sinh_defined _, hn2⟩, ?_⟩
  generalize I.fn .sinh (c + d * x) = X1 at *
  generalize I.ext.fn "F" [c + d * x] = X2 at *
  generalize I.ext.fn "G" [c + d * x] = X3 at *
  generalize P.pow (e + f * x) m = X4 at *
  generalize P.pow X2 n = X5 at *
  generalize P.pow X3 p = X6 at *
  generalize eD1 : b + a * X1 = D1 at *
  generalize eD2 : a + b * X1⁻¹ = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests.heads rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests.heads, rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting.heads], fun E _ => rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests.heads rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests.heads, rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewriting.heads], fun E _ => rubi06_07_09Rule040LinearPowerTimesTwoPowersOfFunctionOfLinearOverLinearInCschRewritingWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

end OSR.Rubi
