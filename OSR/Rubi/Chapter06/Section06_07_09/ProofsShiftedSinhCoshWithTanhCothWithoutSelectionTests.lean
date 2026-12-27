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

def rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests : CalculusRule := { rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion with
  id := "integration.rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:62"
  conditions := [] }

noncomputable def rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.heads

theorem rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests.conditions rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests.body rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests.result rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests, rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion, List.forall_mem_nil, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  simp only [L.sinh_add (I.ext.fn "w" [x]) k, L.fn.tanh_eq, L.cosh_add (I.ext.fn "w" [x]) k,
    L.fn.sech_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := I.fn .sinh (I.ext.fn "w" [x])
      * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .sinh (I.ext.fn "w" [x]) * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) n
      * (I.fn .sinh (I.ext.fn "w" [x]) * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, L.cosh_defined _⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, (L.fn.sech_of _ (L.fn.tanh_ne _ H5))⟩,
      ⟨H4, H5⟩, hp1.1⟩, L.cosh_defined _, ?_⟩
  have hx1 : I.fn .cosh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.tanh_ne _ H5)
  have hn1 : I.fn .sinh (I.ext.fn "w" [x]) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show I.fn .sinh (I.ext.fn "w" [x])
        * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹ = I.fn .sinh (I.ext.fn "w" [x])
        * (1 / I.fn .cosh (I.ext.fn "w" [x])) by (generalize I.fn .sinh (I.ext.fn "w" [x]) = X3 at *; generalize I.fn .cosh (I.ext.fn "w" [x]) = X2 at *; field_simp), h, zero_mul])
  linear_combination (norm := (field_simp; ring))
      (P.pow (I.fn .sinh (I.ext.fn "w" [x]) * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) n
          * I.fn .cosh k / I.fn .sinh (I.ext.fn "w" [x])) * L.fn.hsq (I.ext.fn "w" [x])

theorem rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests.heads rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests.heads, rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests.heads rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests.heads, rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule064SinhOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

def rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests : CalculusRule := { rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion with
  id := "integration.rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:63"
  conditions := [] }

noncomputable def rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.heads

theorem rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests.conditions rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests.body rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests.result rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests, rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion, List.forall_mem_nil, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  simp only [L.cosh_add (I.ext.fn "w" [x]) k, L.fn.coth_eq, L.sinh_add (I.ext.fn "w" [x]) k,
    L.fn.csch_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := I.fn .cosh (I.ext.fn "w" [x])
      * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .cosh (I.ext.fn "w" [x]) * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) n
      * (I.fn .cosh (I.ext.fn "w" [x]) * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, L.sinh_defined _⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, (L.fn.csch_of _ (L.fn.coth_ne _ H5))⟩,
      ⟨H4, H5⟩, hp1.1⟩, L.cosh_defined _, ?_⟩
  have hx1 : I.fn .sinh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.coth_ne _ H5)
  have hn1 : I.fn .cosh (I.ext.fn "w" [x]) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show I.fn .cosh (I.ext.fn "w" [x])
        * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹ = I.fn .cosh (I.ext.fn "w" [x])
        * (1 / I.fn .sinh (I.ext.fn "w" [x])) by (generalize I.fn .cosh (I.ext.fn "w" [x]) = X3 at *; generalize I.fn .sinh (I.ext.fn "w" [x]) = X2 at *; field_simp), h, zero_mul])
  linear_combination (norm := (field_simp; ring))
      (-(P.pow (I.fn .cosh (I.ext.fn "w" [x]) * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) n
          * I.fn .cosh k) / I.fn .cosh (I.ext.fn "w" [x])) * L.fn.hsq (I.ext.fn "w" [x])

theorem rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests.heads rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests.heads, rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests.heads rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests.heads, rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule065CoshOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

def rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests : CalculusRule := { rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion with
  id := "integration.rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:64"
  conditions := [] }

noncomputable def rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.heads

theorem rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests.conditions rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests.body rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests.result rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests, rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion, List.forall_mem_nil, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  simp only [L.sinh_add (I.ext.fn "w" [x]) k, L.fn.coth_eq, L.cosh_add (I.ext.fn "w" [x]) k,
    L.fn.csch_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := I.fn .cosh (I.ext.fn "w" [x])
      * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .cosh (I.ext.fn "w" [x]) * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) n
      * (I.fn .cosh (I.ext.fn "w" [x]) * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, L.cosh_defined _⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, (L.fn.csch_of _ (L.fn.coth_ne _ H5))⟩,
      ⟨H4, H5⟩, hp1.1⟩, L.sinh_defined _, ?_⟩
  have hx1 : I.fn .sinh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.coth_ne _ H5)
  have hn1 : I.fn .cosh (I.ext.fn "w" [x]) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show I.fn .cosh (I.ext.fn "w" [x])
        * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹ = I.fn .cosh (I.ext.fn "w" [x])
        * (1 / I.fn .sinh (I.ext.fn "w" [x])) by (generalize I.fn .cosh (I.ext.fn "w" [x]) = X3 at *; generalize I.fn .sinh (I.ext.fn "w" [x]) = X2 at *; field_simp), h, zero_mul])
  linear_combination (norm := (field_simp; ring))
      (-(P.pow (I.fn .cosh (I.ext.fn "w" [x]) * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) n
          * I.fn .sinh k) / I.fn .cosh (I.ext.fn "w" [x])) * L.fn.hsq (I.ext.fn "w" [x])

theorem rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests.heads rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests.heads, rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests.heads rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests.heads, rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule066SinhOfLinearInFunctionTimesPowerOfCothOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

def rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests : CalculusRule := { rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion with
  id := "integration.rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:65"
  conditions := [] }

noncomputable def rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.heads

theorem rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests.conditions rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests.body rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests.result rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests, rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion, List.forall_mem_nil, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hF ⊢
  generalize env "k" = k, env "n" = n at *
  simp only [L.cosh_add (I.ext.fn "w" [x]) k, L.fn.tanh_eq, L.sinh_add (I.ext.fn "w" [x]) k,
    L.fn.sech_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := I.fn .sinh (I.ext.fn "w" [x])
      * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .sinh (I.ext.fn "w" [x]) * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) n
      * (I.fn .sinh (I.ext.fn "w" [x]) * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, L.sinh_defined _⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, (L.fn.sech_of _ (L.fn.tanh_ne _ H5))⟩,
      ⟨H4, H5⟩, hp1.1⟩, L.sinh_defined _, ?_⟩
  have hx1 : I.fn .cosh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.tanh_ne _ H5)
  have hn1 : I.fn .sinh (I.ext.fn "w" [x]) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show I.fn .sinh (I.ext.fn "w" [x])
        * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹ = I.fn .sinh (I.ext.fn "w" [x])
        * (1 / I.fn .cosh (I.ext.fn "w" [x])) by (generalize I.fn .sinh (I.ext.fn "w" [x]) = X3 at *; generalize I.fn .cosh (I.ext.fn "w" [x]) = X2 at *; field_simp), h, zero_mul])
  linear_combination (norm := (field_simp; ring))
      (P.pow (I.fn .sinh (I.ext.fn "w" [x]) * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) n
          * I.fn .sinh k / I.fn .sinh (I.ext.fn "w" [x])) * L.fn.hsq (I.ext.fn "w" [x])

theorem rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests.heads rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests.heads, rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests.heads rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests.heads, rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansion.heads], fun E _ => rubi06_07_09Rule067CoshOfLinearInFunctionTimesPowerOfTanhOfFunctionExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

end OSR.Rubi
