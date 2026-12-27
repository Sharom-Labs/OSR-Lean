module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules017To018
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReductionDerivative
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi07_01_06Rule017ArcsinhOfFunctionReduction` where the inner function is differentiable. -/
def rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction : CalculusRule := {rubi07_01_06Rule017ArcsinhOfFunctionReduction with
  id := rubi07_01_06Rule017ArcsinhOfFunctionReduction.id ++ "DifferentiableFunction"
  conditions := rubi07_01_06Rule017ArcsinhOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arcsinh
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (hi : HasDifferentiableInverseOn (I.fn .arcsinh) (I.fnDefined .arcsinh))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction.conditions rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction.body
        rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction.result rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction, rubi07_01_06Rule017ArcsinhOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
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
  obtain ⟨hu, hf⟩ := hF
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN ((dd _).1 hc.2 x hN)
  have hr := ic.arcsinh_root _ hf
  have h0 := L.root_ne_zero hr.1 hr.2
  refine ⟨⟨k1, ⟨⟨hu, hr.1⟩, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FunctionHasDerivativeAt.arcsinh ic hf rfl⟩, ?_⟩
  ring

theorem rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction.heads
    rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (.arcsinh_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction.heads]) hE) (differentiableHeadHasItsMeaning_real
          (by simp [rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

theorem rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction.heads
    rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)
        (.arcsinh_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction.heads]) hE)
          (differentiableHeadHasItsMeaning_complex (by simp [rubi07_01_06Rule017ArcsinhOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

/-- `rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction` where the inner function is differentiable. -/
def rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction : CalculusRule := {rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction with
  id := rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.id ++ "DifferentiableFunction"
  conditions := rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arcsinh
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (hi : HasDifferentiableInverseOn (I.fn .arcsinh) (I.fnDefined .arcsinh))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction.conditions rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction.body
        rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction.result rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction, rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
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
  have hcd := hc.2.2.2.2.2
  have H1 := hc.1
  have H2 := hc.2.1
  have hP := hF.1
  have hF' := hF.2
  have hN' := hN.mono fun v h => h.2
  have hf := hF'.2
  have hu := hF'.1
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' ((dd _).1 hcd x hN')
  have hr := ic.arcsinh_root _ hf
  have h0 := L.root_ne_zero hr.1 hr.2
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨⟨hu, hr.1⟩, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2,
      FunctionHasDerivativeAt.arcsinh ic hf rfl⟩, ?_⟩
  linear_combination (P.pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" *
      (I.fn .arcsinh) (I.ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction.heads
    rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (.arcsinh_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction.heads]) hE) (differentiableHeadHasItsMeaning_real
          (by simp [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

theorem rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction.heads
    rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)
        (.arcsinh_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction.heads]) hE)
          (differentiableHeadHasItsMeaning_complex (by simp [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

end

end OSR.Rubi
