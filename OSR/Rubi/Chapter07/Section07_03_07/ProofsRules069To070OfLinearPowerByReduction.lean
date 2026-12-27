module

public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Registry
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules069To070
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction` where the inner function is differentiable. -/
def rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction : CalculusRule := {rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction with
  id := rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.id ++ "DifferentiableFunction"
  conditions := rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctanh
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (hi : HasDifferentiableInverseOn (I.fn .arctanh) (I.fnDefined .arctanh))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction.conditions rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction.body
        rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction.result rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction, rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
        DefinedWithPowers,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  have hcd := hc.2.2.2.2.2
  have H1 := hc.1
  have H2 := hc.2.1
  have hP := hF.1
  have hF' := hF.2
  have hN' := hN.mono fun v h => h.2
  have hf := hF'.2
  have hu := hF'.1
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' ((dd _).1 hcd x hN')
  have h0 : 1 + -1 * I.ext.fn "u" [x] ^ 2 ≠ 0 := fun h => ic.arctanh_ne _ hf
      (by linear_combination h)
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨hu, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2, FunctionHasDerivativeAt.arctanh ic hf rfl⟩, ?_⟩
  linear_combination (P.pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" *
      (I.fn .arctanh) (I.ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction.heads
    rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (.arctanh_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction.heads]) hE) (differentiableHeadHasItsMeaning_real
          (by simp [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

theorem rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction.heads
    rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)
        (.arctanh_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction.heads]) hE)
          (differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

/-- `rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction` where the inner function is differentiable. -/
def rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction : CalculusRule := {rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction with
  id := rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.id ++ "DifferentiableFunction"
  conditions := rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctanh
      (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))]) (.args [])]}

noncomputable def rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (hi : HasDifferentiableInverseOn (I.fn .arctanh) (I.fnDefined .arctanh))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction.conditions rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction.body
        rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction.result rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction, rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
        DefinedWithPowers,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  have e0 : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simp only [e0, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const,
      zpow_neg, zpow_one] at hc
  have hcd := hc.2.2.2.2.2
  have H1 := hc.1
  have H2 := hc.2.1
  have hP := hF.1
  have hF' := hF.2
  have hN' := hN.mono fun v h => h.2
  have hf := hF'.2
  have hu := hF'.1.1
  obtain ⟨k1, k2⟩ := rd.hasDerivAt_unknown_of_differentiableAt_comp_inv hi hN' ((dd _).1 hcd x hN')
  have hu0 : I.ext.fn "u" [x] ≠ 0 := hF'.1.2
  have hw : 1 - (I.ext.fn "u" [x])⁻¹ ^ 2 ≠ 0 := ic.arctanh_ne _ hf
  have h0 : 1 + -1 * I.ext.fn "u" [x] ^ 2 ≠ 0 := by
    intro h
    refine hw ?_
    field_simp
    linear_combination -1 * h
  have e1 : (1 + -(I.ext.fn "u" [x])⁻¹ ^ 2)⁻¹ * (-1 * (I.ext.fn "u" [x] ^ 2)⁻¹) =
      (1 + -1 * I.ext.fn "u" [x] ^ 2)⁻¹ := by
    have h1 : I.ext.fn "u" [x] ^ 2 - 1 ≠ 0 := fun h => h0 (by linear_combination -1 * h)
    rw [show 1 + -(I.ext.fn "u" [x])⁻¹ ^ 2 = (I.ext.fn "u" [x] ^ 2 - 1) * (I.ext.fn "u"
        [x] ^ 2)⁻¹ by field_simp; ring,
      show 1 + -1 * I.ext.fn "u" [x] ^ 2 = -(I.ext.fn "u" [x] ^ 2 - 1) by ring]
    field_simp
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨hu, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2, FunctionHasDerivativeAt.arctanh ic hf rfl⟩, ?_⟩
  linear_combination (P.pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" *
      (I.fn .arctanh) (I.ext.fn "u" [x])⁻¹)) * mul_inv_cancel₀ hdm +
    P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x) * env "b" * (env "d" *
        (env "m" + 1))⁻¹ *
      I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [x] * e1

theorem rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction.heads
    rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (.arctanh_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction.heads]) hE) (differentiableHeadHasItsMeaning_real
          (by simp [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

theorem rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction.heads
    rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)
        (.arctanh_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction.heads]) hE)
          (differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

end

end OSR.Rubi
