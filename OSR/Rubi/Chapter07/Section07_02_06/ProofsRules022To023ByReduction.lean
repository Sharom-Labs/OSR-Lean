module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules022To023
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReductionDerivative
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi07_02_06Rule022ArccoshOfFunctionReduction` where the inner function is differentiable. -/
def rubi07_02_06Rule022ArccoshOfFunctionReductionDifferentiableFunction : CalculusRule := {rubi07_02_06Rule022ArccoshOfFunctionReduction with
  id := rubi07_02_06Rule022ArccoshOfFunctionReduction.id ++ "DifferentiableFunction"
  conditions := rubi07_02_06Rule022ArccoshOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arccosh
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rubi07_02_06Rule022ArccoshOfFunctionReductionDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi07_02_06Rule022ArccoshOfFunctionReductionDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (cc : ArccoshDerivativeLaws I) (he : ∀ u,
    I.fnDefined .arccosh u → -1 + u ≠ 0)
    (hi : HasDifferentiableInverseOn (I.fn .arccosh) (I.fnDefined .arccosh))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_06Rule022ArccoshOfFunctionReductionDifferentiableFunction.conditions rubi07_02_06Rule022ArccoshOfFunctionReductionDifferentiableFunction.body
        rubi07_02_06Rule022ArccoshOfFunctionReductionDifferentiableFunction.result rubi07_02_06Rule022ArccoshOfFunctionReductionDifferentiableFunction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_06Rule022ArccoshOfFunctionReductionDifferentiableFunction) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_06Rule022ArccoshOfFunctionReductionDifferentiableFunction, rubi07_02_06Rule022ArccoshOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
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
  obtain ⟨hr1, hr2, hr3⟩ := cc.root _ hf
  have h0 := mul_ne_zero (L.root_ne_zero hr1 (he _ hf)) (L.root_ne_zero hr2 hr3)
  refine ⟨⟨k1, ⟨⟨⟨hu, hr1⟩, hu, hr2⟩, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FunctionHasDerivativeAt.arccosh cc hf (he _ hf) rfl⟩, ?_⟩
  ring

theorem rubi07_02_06Rule022ArccoshOfFunctionReductionDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule022ArccoshOfFunctionReductionDifferentiableFunction.heads
    rubi07_02_06Rule022ArccoshOfFunctionReductionDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule022ArccoshOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi07_02_06Rule022ArccoshOfFunctionReductionDifferentiableFunction_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E)
        (fun u h => fun h0 => Complex.slitPlane_ne_zero h (by linear_combination h0))
        (.arccosh_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_02_06Rule022ArccoshOfFunctionReductionDifferentiableFunction.heads]) hE)
          (differentiableHeadHasItsMeaning_complex (by simp [rubi07_02_06Rule022ArccoshOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

/-- `rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction` where the inner function is differentiable. -/
def rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableFunction : CalculusRule := {rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction with
  id := rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.id ++ "DifferentiableFunction"
  conditions := rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arccosh
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (cc : ArccoshDerivativeLaws I) (he : ∀ u,
    I.fnDefined .arccosh u → -1 + u ≠ 0)
    (hi : HasDifferentiableInverseOn (I.fn .arccosh) (I.fnDefined .arccosh))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableFunction.conditions rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableFunction.body
        rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableFunction.result rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableFunction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableFunction) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableFunction, rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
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
  obtain ⟨hr1, hr2, hr3⟩ := cc.root _ hf
  have h0 := mul_ne_zero (L.root_ne_zero hr1 (he _ hf)) (L.root_ne_zero hr2 hr3)
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨⟨⟨hu, hr1⟩, hu, hr2⟩, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2,
      FunctionHasDerivativeAt.arccosh cc hf (he _ hf) rfl⟩, ?_⟩
  linear_combination (P.pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" *
      (I.fn .arccosh) (I.ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableFunction.heads
    rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableFunction_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E)
        (fun u h => fun h0 => Complex.slitPlane_ne_zero h (by linear_combination h0))
        (.arccosh_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableFunction.heads]) hE)
          (differentiableHeadHasItsMeaning_complex (by simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableFunction.heads]) hE)⟩


/-- Require the derivative of `u` only on neighborhoods of the weighted source. -/
def rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableOnSource : CalculusRule := { rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction with
  id := rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.id ++ "DifferentiableOnSource"
  conditions := rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.conditions ++
    [.pred ⟨"osr1", "differentiable"⟩ "x"
      (.args [.app2 .add (.fn "u" (.args [.var "x"])) (.app2 .mul (.int 0) rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.body)]) (.args [])] }

noncomputable def rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableOnSource.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

private theorem rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableOnSource_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (cc : ArccoshDerivativeLaws I) (he : ∀ u,
    I.fnDefined .arccosh u → -1 + u ≠ 0)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableOnSource.conditions rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableOnSource.body
        rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableOnSource.result rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableOnSource.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableOnSource) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableOnSource, rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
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
  have hf := hF'.2
  have hu := hF'.1
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at (hN.mono fun _ h => h.2.1)
    ((dd _).1 hcd x (hN.mono fun _ h => ⟨h.2.1, h⟩))
  obtain ⟨hr1, hr2, hr3⟩ := cc.root _ hf
  have h0 := mul_ne_zero (L.root_ne_zero hr1 (he _ hf)) (L.root_ne_zero hr2 hr3)
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨⟨⟨hu, hr1⟩, hu, hr2⟩, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, ⟨k2, hN.mono fun _ h => h.2.1⟩,
      FunctionHasDerivativeAt.arccosh cc hf (he _ hf) rfl⟩, ?_⟩
  linear_combination (P.pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" *
      (I.fn .arccosh) (I.ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableOnSource_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableOnSource.heads
    rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableOnSource .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableOnSource.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableOnSource_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E)
        (fun u h => fun h0 => Complex.slitPlane_ne_zero h (by linear_combination h0))
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableOnSource.heads]) hE)
          (differentiableHeadHasItsMeaning_complex (by simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableOnSource.heads]) hE)⟩


/-- For a nonempty weighted source the literal reduction requires precisely the
local differentiability guard, not a condition on all neighborhoods of `arccosh(u)`. -/
theorem rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction_source_differentiability_necessary
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (env : String → 𝕜)
    (hc : ∀ c ∈ rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.conditions, ConditionHoldsWithPowers I P env c)
    (H : ∀ t, (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.body) →
      ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.integrals[0].2)
    (hs : ∃ v, DefinedWithPowers I P (Function.update env "x" v) rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.body) :
    ∀ c ∈ rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableOnSource.conditions, ConditionHoldsWithPowers I P env c := by
  intro c hm
  simp only [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionDifferentiableOnSource, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact hc c hm
  obtain ⟨v, hv⟩ := hs
  refine ⟨trivial, ⟨⟨v, ⟨hv.2.2.2.1, trivial, hv⟩⟩, trivial⟩, (dd _).2 fun t ht => ?_⟩
  have hF := ht.mono fun y hy => hy.2.2
  have hR := (H t hF).self_of_nhds
  simp only [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction, List.getElem_cons_zero, DefinedWithPowers, DefinedArgumentsWithPowers, DefinedSomewhere,
    evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodies, eval, evalArguments, Defined,
    DefinedArguments, Function.update_self, true_and, and_true, rd.dom] at hR
  simpa [evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Function.update_self] using hR.1.2.2.2

end

end OSR.Rubi
