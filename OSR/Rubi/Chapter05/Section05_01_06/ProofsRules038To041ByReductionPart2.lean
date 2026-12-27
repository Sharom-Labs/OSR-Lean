module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules038To041
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReductionDerivative
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi05_01_06Rule038ArcsinOfFunctionReduction` where the inner function is differentiable. -/
def rubi05_01_06Rule038ArcsinOfFunctionReductionDifferentiableFunction : CalculusRule := {rubi05_01_06Rule038ArcsinOfFunctionReduction with
  id := rubi05_01_06Rule038ArcsinOfFunctionReduction.id ++ "DifferentiableFunction"
  conditions := rubi05_01_06Rule038ArcsinOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arcsin
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rubi05_01_06Rule038ArcsinOfFunctionReductionDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_01_06Rule038ArcsinOfFunctionReductionDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (he : ∀ u,
    I.fnDefined .arcsin u → 1 - u ^ 2 ≠ 0)
    (hi : HasDifferentiableInverseOn (I.fn .arcsin) (I.fnDefined .arcsin))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule038ArcsinOfFunctionReductionDifferentiableFunction.conditions rubi05_01_06Rule038ArcsinOfFunctionReductionDifferentiableFunction.body
        rubi05_01_06Rule038ArcsinOfFunctionReductionDifferentiableFunction.result rubi05_01_06Rule038ArcsinOfFunctionReductionDifferentiableFunction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_06Rule038ArcsinOfFunctionReductionDifferentiableFunction) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_06Rule038ArcsinOfFunctionReductionDifferentiableFunction, rubi05_01_06Rule038ArcsinOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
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
  have hr := ic.arcsin_root _ hf
  have he1 : 1 + -1 * I.ext.fn "u" [x] ^ 2 = 1 - I.ext.fn "u" [x] ^ 2 := by ring
  have h0 := L.root_ne_zero hr (he _ hf)
  rw [he1]
  refine ⟨⟨k1, ⟨⟨hu, hr⟩, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FunctionHasDerivativeAt.arcsin ic hf (he _ hf) rfl⟩, ?_⟩
  simp only [← sub_eq_add_neg]
  ring

theorem rubi05_01_06Rule038ArcsinOfFunctionReductionDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule038ArcsinOfFunctionReductionDifferentiableFunction.heads
    rubi05_01_06Rule038ArcsinOfFunctionReductionDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule038ArcsinOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi05_01_06Rule038ArcsinOfFunctionReductionDifferentiableFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)
        (fun _ h => Complex.slitPlane_ne_zero h) (.arcsin_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule038ArcsinOfFunctionReductionDifferentiableFunction.heads]) hE)
          (differentiableHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule038ArcsinOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

/-- `rubi05_01_06Rule039ArccosOfFunctionReduction` where the inner function is differentiable. -/
def rubi05_01_06Rule039ArccosOfFunctionReductionDifferentiableFunction : CalculusRule := {rubi05_01_06Rule039ArccosOfFunctionReduction with
  id := rubi05_01_06Rule039ArccosOfFunctionReduction.id ++ "DifferentiableFunction"
  conditions := rubi05_01_06Rule039ArccosOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arccos
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rubi05_01_06Rule039ArccosOfFunctionReductionDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_01_06Rule039ArccosOfFunctionReductionDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (he : ∀ u,
    I.fnDefined .arccos u → 1 - u ^ 2 ≠ 0)
    (hi : HasDifferentiableInverseOn (I.fn .arccos) (I.fnDefined .arccos))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule039ArccosOfFunctionReductionDifferentiableFunction.conditions rubi05_01_06Rule039ArccosOfFunctionReductionDifferentiableFunction.body
        rubi05_01_06Rule039ArccosOfFunctionReductionDifferentiableFunction.result rubi05_01_06Rule039ArccosOfFunctionReductionDifferentiableFunction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_06Rule039ArccosOfFunctionReductionDifferentiableFunction) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_06Rule039ArccosOfFunctionReductionDifferentiableFunction, rubi05_01_06Rule039ArccosOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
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
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  have he1 : 1 + -1 * I.ext.fn "u" [x] ^ 2 = 1 - I.ext.fn "u" [x] ^ 2 := by ring
  have h0 := L.root_ne_zero hr (he _ hf)
  rw [he1]
  refine ⟨⟨k1, ⟨⟨hu, hr⟩, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FunctionHasDerivativeAt.arccos ic hf (he _ hf) rfl⟩, ?_⟩
  simp only [← sub_eq_add_neg]
  ring

theorem rubi05_01_06Rule039ArccosOfFunctionReductionDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule039ArccosOfFunctionReductionDifferentiableFunction.heads
    rubi05_01_06Rule039ArccosOfFunctionReductionDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule039ArccosOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi05_01_06Rule039ArccosOfFunctionReductionDifferentiableFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)
        (fun _ h => Complex.slitPlane_ne_zero h) (.arccos_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule039ArccosOfFunctionReductionDifferentiableFunction.heads]) hE)
          (differentiableHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule039ArccosOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

/-- `rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction` where the inner function is differentiable. -/
def rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionDifferentiableFunction : CalculusRule := {rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction with
  id := rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction.id ++ "DifferentiableFunction"
  conditions := rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arcsin
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (he : ∀ u,
    I.fnDefined .arcsin u → 1 - u ^ 2 ≠ 0)
    (hi : HasDifferentiableInverseOn (I.fn .arcsin) (I.fnDefined .arcsin))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionDifferentiableFunction.conditions rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionDifferentiableFunction.body
        rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionDifferentiableFunction.result rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionDifferentiableFunction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionDifferentiableFunction) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionDifferentiableFunction, rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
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
  have hr := ic.arcsin_root _ hf
  have he1 : 1 + -1 * I.ext.fn "u" [x] ^ 2 = 1 - I.ext.fn "u" [x] ^ 2 := by ring
  have h0 := L.root_ne_zero hr (he _ hf)
  rw [he1]
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨⟨hu, hr⟩, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2, FunctionHasDerivativeAt.arcsin ic hf
      (he _ hf) rfl⟩, ?_⟩
  simp only [← sub_eq_add_neg]
  linear_combination (P.pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" * (I.fn .arcsin)
      (I.ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionDifferentiableFunction.heads
    rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionDifferentiableFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)
        (fun _ h => Complex.slitPlane_ne_zero h) (.arcsin_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionDifferentiableFunction.heads]) hE)
          (differentiableHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

/-- `rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction` where the inner function is differentiable. -/
def rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionDifferentiableFunction : CalculusRule := {rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction with
  id := rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction.id ++ "DifferentiableFunction"
  conditions := rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arccos
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (he : ∀ u,
    I.fnDefined .arccos u → 1 - u ^ 2 ≠ 0)
    (hi : HasDifferentiableInverseOn (I.fn .arccos) (I.fnDefined .arccos))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionDifferentiableFunction.conditions rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionDifferentiableFunction.body
        rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionDifferentiableFunction.result rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionDifferentiableFunction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionDifferentiableFunction) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionDifferentiableFunction, rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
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
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  have he1 : 1 + -1 * I.ext.fn "u" [x] ^ 2 = 1 - I.ext.fn "u" [x] ^ 2 := by ring
  have h0 := L.root_ne_zero hr (he _ hf)
  rw [he1]
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨⟨hu, hr⟩, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2, FunctionHasDerivativeAt.arccos ic hf
      (he _ hf) rfl⟩, ?_⟩
  simp only [← sub_eq_add_neg]
  linear_combination (P.pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" * (I.fn .arccos)
      (I.ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionDifferentiableFunction.heads
    rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionDifferentiableFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)
        (fun _ h => Complex.slitPlane_ne_zero h) (.arccos_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionDifferentiableFunction.heads]) hE)
          (differentiableHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

end

end OSR.Rubi
