module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter09.Section09_01.StatedRules002To005
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.ReadsDerivative
import Mathlib.Data.String.Basic
import OSR.Toolkit.ReductionDerivative
import OSR.Toolkit.ReductionExponent
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 9.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi09_01Rule004SinTimesDerivativeReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) 
    (rd : DerivativeHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi09_01Rule004SinTimesDerivativeReduction.conditions rubi09_01Rule004SinTimesDerivativeReduction.body rubi09_01Rule004SinTimesDerivativeReduction.result rubi09_01Rule004SinTimesDerivativeReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi09_01Rule004SinTimesDerivativeReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi09_01Rule004SinTimesDerivativeReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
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
        or_false] at hc hF hN ⊢
  obtain ⟨hN1, hg⟩ := (rd.dom _ _).1 hF.2
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at hN1 hg
  exact ⟨hN1.self_of_nhds, ⟨hN1.self_of_nhds, k2, hN1⟩, by ring⟩

theorem rubi09_01Rule004SinTimesDerivativeReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule004SinTimesDerivativeReduction.heads rubi09_01Rule004SinTimesDerivativeReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule004SinTimesDerivativeReduction.heads, Heads.derivative],
    fun E hE => rubi09_01Rule004SinTimesDerivativeReduction_holds_of_laws (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_01Rule004SinTimesDerivativeReduction.heads]) hE)⟩

theorem rubi09_01Rule004SinTimesDerivativeReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule004SinTimesDerivativeReduction.heads rubi09_01Rule004SinTimesDerivativeReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule004SinTimesDerivativeReduction.heads, Heads.derivative],
    fun E hE => rubi09_01Rule004SinTimesDerivativeReduction_holds_of_laws (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_01Rule004SinTimesDerivativeReduction.heads]) hE)⟩

theorem rubi09_01Rule005CosTimesDerivativeReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) 
    (rd : DerivativeHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi09_01Rule005CosTimesDerivativeReduction.conditions rubi09_01Rule005CosTimesDerivativeReduction.body rubi09_01Rule005CosTimesDerivativeReduction.result rubi09_01Rule005CosTimesDerivativeReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi09_01Rule005CosTimesDerivativeReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi09_01Rule005CosTimesDerivativeReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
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
        or_false] at hc hF hN ⊢
  obtain ⟨hN1, hg⟩ := (rd.dom _ _).1 hF.2
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at hN1 hg
  exact ⟨hN1.self_of_nhds, ⟨hN1.self_of_nhds, k2, hN1⟩, by ring⟩

theorem rubi09_01Rule005CosTimesDerivativeReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule005CosTimesDerivativeReduction.heads rubi09_01Rule005CosTimesDerivativeReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule005CosTimesDerivativeReduction.heads, Heads.derivative],
    fun E hE => rubi09_01Rule005CosTimesDerivativeReduction_holds_of_laws (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_01Rule005CosTimesDerivativeReduction.heads]) hE)⟩

theorem rubi09_01Rule005CosTimesDerivativeReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule005CosTimesDerivativeReduction.heads rubi09_01Rule005CosTimesDerivativeReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule005CosTimesDerivativeReduction.heads, Heads.derivative],
    fun E hE => rubi09_01Rule005CosTimesDerivativeReduction_holds_of_laws (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_01Rule005CosTimesDerivativeReduction.heads]) hE)⟩

theorem rubi09_01Rule002ExpPowerTimesDerivativeReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (B : ExponentialBaseLaws I P) 
    (rd : DerivativeHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi09_01Rule002ExpPowerTimesDerivativeReduction.conditions rubi09_01Rule002ExpPowerTimesDerivativeReduction.body rubi09_01Rule002ExpPowerTimesDerivativeReduction.result rubi09_01Rule002ExpPowerTimesDerivativeReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi09_01Rule002ExpPowerTimesDerivativeReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi09_01Rule002ExpPowerTimesDerivativeReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
      assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm, Bool.and_self,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
        DefinedWithPowers,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  obtain ⟨hl, hpF⟩ := B.defined (env "F") (env "a") (env "b") 0 x
    (hN.mono fun v h => by simpa only [zero_mul, add_zero] using h.1.1) (.inl hc.2.1)
  have hq := L.shift (v := env "c" * P.pow (env "F") (env "a" + env "b" * x)) (e := env "p" + -1)
    (r := P.pow (env "c" * P.pow (env "F") (env "a" + env "b" * x)) (env "p") *
      (env "c" * P.pow (env "F") (env "a" + env "b" * x))⁻¹) 1 (-1) hF.1.2 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_one])
  have hX := mul_inv_cancel₀ (L.pow.ne_zero _ _ hF.1.2)
  simp only [hq.2]
  obtain ⟨hN1, hg⟩ := (rd.dom _ _).1 hF.2.2
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at hN1 hg
  refine ⟨⟨hF.1, hN1.self_of_nhds⟩, ⟨⟨⟨hF.1, hN1.self_of_nhds⟩, hl⟩, ⟨k2, hN1⟩, rfl, hl, hpF⟩, ?_⟩
  linear_combination env "p" * P.pow (env "c" * P.pow (env "F") (env "a" + env "b" * x))
      (env "p") * I.ln (env "F") * env "b" * I.ext.fn "g" [x] * hX

theorem rubi09_01Rule002ExpPowerTimesDerivativeReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule002ExpPowerTimesDerivativeReduction.heads rubi09_01Rule002ExpPowerTimesDerivativeReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule002ExpPowerTimesDerivativeReduction.heads, Heads.derivative],
    fun E hE => rubi09_01Rule002ExpPowerTimesDerivativeReduction_holds_of_laws (.realWithHeads E) (.real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_01Rule002ExpPowerTimesDerivativeReduction.heads]) hE)⟩

theorem rubi09_01Rule002ExpPowerTimesDerivativeReduction_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi09_01Rule002ExpPowerTimesDerivativeReduction.heads rubi09_01Rule002ExpPowerTimesDerivativeReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule002ExpPowerTimesDerivativeReduction.heads, Heads.derivative],
    fun E hE => rubi09_01Rule002ExpPowerTimesDerivativeReduction_holds_of_laws (.complexWithHeads E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_01Rule002ExpPowerTimesDerivativeReduction.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi09_01Rule002ExpPowerTimesDerivativeReduction`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi09_01Rule002ExpPowerTimesDerivativeReductionWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi09_01Rule002ExpPowerTimesDerivativeReduction.withConstantsOffCut with id := "integration.rubi09_01Rule002ExpPowerTimesDerivativeReductionWithConstantsOffCut" }

/-- The heads of `rubi09_01Rule002ExpPowerTimesDerivativeReductionWithConstantsOffCut`. -/
noncomputable def rubi09_01Rule002ExpPowerTimesDerivativeReductionWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi09_01Rule002ExpPowerTimesDerivativeReduction.heads

theorem rubi09_01Rule002ExpPowerTimesDerivativeReductionWithConstantsOffCut_holds_complex : OSR.Rubi.rubi09_01Rule002ExpPowerTimesDerivativeReductionWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi09_01Rule002ExpPowerTimesDerivativeReductionWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi09_01Rule002ExpPowerTimesDerivativeReduction.heads] <;> decide) rubi09_01Rule002ExpPowerTimesDerivativeReduction_holds_off_all_cuts

end

end OSR.Rubi
