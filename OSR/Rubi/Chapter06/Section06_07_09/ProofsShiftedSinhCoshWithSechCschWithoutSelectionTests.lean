module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules021To071
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationFunctions

@[expose] public section
noncomputable section

/-! # Hyperbolic rewrites without Rubi’s rule selection tests. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests : CalculusRule := { rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion with
  id := "integration.rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:66"
  conditions := [] }

noncomputable def rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.heads

theorem rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests.conditions rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests.body rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests.result rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests, rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion, List.forall_mem_nil, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  simp only [L.sinh_add (I.ext.fn "w" [x]) k, L.fn.sech_eq, L.fn.tanh_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .cosh (I.ext.fn "w" [x]))⁻¹ n
      * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, (L.fn.tanh_of _ (L.fn.sech_ne _ H5))⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, H5⟩, hp1.1⟩,
      ⟨L.cosh_defined _, L.sinh_defined _⟩, ?_⟩
  have hx1 : I.fn .cosh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.sech_ne _ H5)
  generalize I.ext.fn "w" [x] = X1 at *
  generalize I.fn .cosh X1 = X2 at *
  generalize P.pow X2⁻¹ n = X3 at *
  generalize I.fn .sinh X1 = X4 at *
  generalize I.fn .cosh k = X5 at *
  generalize I.fn .sinh k = X6 at *
  field_simp

theorem rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests.heads rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests.heads, rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests.heads rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests.heads, rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule068SinhOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

def rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests : CalculusRule := { rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion with
  id := "integration.rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:67"
  conditions := [] }

noncomputable def rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.heads

theorem rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests.conditions rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests.body rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests.result rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests, rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion, List.forall_mem_nil, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  simp only [L.cosh_add (I.ext.fn "w" [x]) k, L.fn.csch_eq, L.fn.coth_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .sinh (I.ext.fn "w" [x]))⁻¹ n
      * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, (L.fn.coth_of _ (L.fn.csch_ne _ H5))⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, H5⟩, hp1.1⟩,
      ⟨L.cosh_defined _, L.sinh_defined _⟩, ?_⟩
  have hx1 : I.fn .sinh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.csch_ne _ H5)
  generalize I.ext.fn "w" [x] = X1 at *
  generalize I.fn .sinh X1 = X2 at *
  generalize P.pow X2⁻¹ n = X3 at *
  generalize I.fn .cosh X1 = X4 at *
  generalize I.fn .cosh k = X5 at *
  generalize I.fn .sinh k = X6 at *
  field_simp

theorem rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests.heads rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests.heads, rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests.heads rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests.heads, rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule069CoshOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

def rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests : CalculusRule := { rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion with
  id := "integration.rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:68"
  conditions := [] }

noncomputable def rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.heads

theorem rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests.conditions rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests.body rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests.result rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests, rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion, List.forall_mem_nil, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  simp only [L.sinh_add (I.ext.fn "w" [x]) k, L.fn.csch_eq, L.fn.coth_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .sinh (I.ext.fn "w" [x]))⁻¹ n
      * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, (L.fn.coth_of _ (L.fn.csch_ne _ H5))⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, H5⟩, hp1.1⟩,
      ⟨L.sinh_defined _, L.cosh_defined _⟩, ?_⟩
  have hx1 : I.fn .sinh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.csch_ne _ H5)
  generalize I.ext.fn "w" [x] = X1 at *
  generalize I.fn .sinh X1 = X2 at *
  generalize P.pow X2⁻¹ n = X3 at *
  generalize I.fn .cosh k = X4 at *
  generalize I.fn .cosh X1 = X5 at *
  generalize I.fn .sinh k = X6 at *
  field_simp
  ring

theorem rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests.heads rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests.heads, rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests.heads rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests.heads, rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule070SinhOfLinearInFunctionTimesPowerOfCschOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

def rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests : CalculusRule := { rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion with
  id := "integration.rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:69"
  conditions := [] }

noncomputable def rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.heads

theorem rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests.conditions rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests.body rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests.result rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests, rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion, List.forall_mem_nil, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  simp only [L.cosh_add (I.ext.fn "w" [x]) k, L.fn.sech_eq, L.fn.tanh_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .cosh (I.ext.fn "w" [x]))⁻¹ n
      * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, (L.fn.tanh_of _ (L.fn.sech_ne _ H5))⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, H5⟩, hp1.1⟩,
      ⟨L.sinh_defined _, L.cosh_defined _⟩, ?_⟩
  have hx1 : I.fn .cosh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.sech_ne _ H5)
  generalize I.ext.fn "w" [x] = X1 at *
  generalize I.fn .cosh X1 = X2 at *
  generalize P.pow X2⁻¹ n = X3 at *
  generalize I.fn .cosh k = X4 at *
  generalize I.fn .sinh X1 = X5 at *
  generalize I.fn .sinh k = X6 at *
  field_simp
  ring

theorem rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests.heads rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests.heads, rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests.heads rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests.heads, rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule071CoshOfLinearInFunctionTimesPowerOfSechOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

end OSR.Rubi
