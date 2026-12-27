module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_01.StatedRules002To005
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReadsDerivative
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.PrincipalValues.TurnedBranchLaws
import OSR.Toolkit.ExponentialDerivativeParts
import OSR.Toolkit.ReductionDerivative

@[expose] public section
noncomputable section

/-! # DerivativePartsWithoutSelectionTests -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest : CalculusRule := { rubi09_01Rule004SinTimesDerivativeReduction with
    id := "integration.rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest"
    conditions := [] }

noncomputable def rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest.heads : List HeadSemantics := [OSR.Heads.derivative]

theorem rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (rd : DerivativeHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest.conditions rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest.body rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest.result rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest, rubi09_01Rule004SinTimesDerivativeReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
      assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
        DefinedWithPowers,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hF hN ⊢
  obtain ⟨hN1, hg⟩ := (rd.dom _ _).1 hF.2
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at hN1 hg
  exact ⟨hN1.self_of_nhds, ⟨hN1.self_of_nhds, k2, hN1⟩, by ring⟩

theorem rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest.heads rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest.heads, Heads.derivative],
    fun E hE => rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest_holds_of_laws (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest.heads]) hE)⟩

theorem rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest.heads rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest.heads, Heads.derivative],
    fun E hE => rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest_holds_of_laws (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_01Rule004SinTimesDerivativeReductionWithoutSlopeTest.heads]) hE)⟩

def rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest : CalculusRule := { rubi09_01Rule005CosTimesDerivativeReduction with
    id := "integration.rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest"
    conditions := [] }

noncomputable def rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest.heads : List HeadSemantics := [OSR.Heads.derivative]

theorem rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (rd : DerivativeHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest.conditions rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest.body rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest.result rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest, rubi09_01Rule005CosTimesDerivativeReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
      assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
        DefinedWithPowers,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hF hN ⊢
  obtain ⟨hN1, hg⟩ := (rd.dom _ _).1 hF.2
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at hN1 hg
  exact ⟨hN1.self_of_nhds, ⟨hN1.self_of_nhds, k2, hN1⟩, by ring⟩

theorem rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest.heads rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest.heads, Heads.derivative],
    fun E hE => rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest_holds_of_laws (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest.heads]) hE)⟩

theorem rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest.heads rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest.heads, Heads.derivative],
    fun E hE => rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest_holds_of_laws (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_01Rule005CosTimesDerivativeReductionWithoutSlopeTest.heads]) hE)⟩

def rubi09_01Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests : CalculusRule := { rubi09_01Rule002ExpPowerTimesDerivativeReduction with
    id := "integration.rubi09_01Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests"
    conditions := [.or (.ne (.var "b") (.int 0)) (.defined (.app1 .ln (.var "F")))] }

noncomputable def rubi09_01Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads : List HeadSemantics := [OSR.Heads.derivative]

theorem rubi09_01Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads rubi09_01Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads, Heads.derivative],
    fun E hE => reductionHoldsForAllExponents_exponential_parts (.realWithHeads E) (.real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_01Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads]) hE)⟩

theorem rubi09_01Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi09_01Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads rubi09_01Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads, Heads.derivative],
    fun E hE => reductionHoldsForAllExponents_exponential_parts (.complexWithHeads E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_01Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads]) hE)⟩


theorem rubi09_01Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests_holds_complex :
    rubi09_01Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.HoldsForAllExponentsWithHeads rubi09_01Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide)
    (by simp [rubi09_01Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads, AllHeadsHaveMeaning, Heads.derivative]) (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => by
      exact reductionHoldsForAllExponents_exponential_parts (InterpretationLaws.turned_of_pos E h0 h1) (ExponentialBaseLaws.turned E δ) (by
        have h := derivativeHeadHasItsMeaning_complex (by simp [rubi09_01Rule002ExpPowerTimesDerivativeReductionWithoutSelectionTests.heads]) hE
        exact ⟨h.val, h.dom⟩)

end

end OSR.Rubi
