module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules022To023
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.OffCutThin
import Mathlib.Data.String.Basic
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: rules for `arccosh(u)` over ℝ, inside the domain (core v2 layout, docs/core-v2.md)

The conditions are on `u + 0 f(u)`, which is `u` where the integrand has a value. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi07_02_06Rule022ArccoshOfFunctionReduction` over ℝ, off the end points of the domain of `arccosh`, where the inner function is
differentiable and not constant. -/
def rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction : CalculusRule := {rubi07_02_06Rule022ArccoshOfFunctionReduction with
  id := rubi07_02_06Rule022ArccoshOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi07_02_06Rule022ArccoshOfFunctionReduction.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), .app1 .arccosh (.fn "u" (.args [.var "x"])))]
  offCutReal := [(.app2 .add (.int (-1)) (.fn "u" (.args [.var "x"])))]}

noncomputable def rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction_holds_real_with_heads_aux {E : HeadInterpretation ℝ} (L : InterpretationLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E))
    (cc : ArccoshDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E))
    (rd : DerivativeHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction.conditions
      (undefinedOnBranchCutsOf rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction.body [(.app2 .add (.int (-1)) (.fn "u" (.args [.var "x"])))])
        rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction.result rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction.integrals := by
  refine L.reduction_near_cut (derivative% rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction) rfl
      (by decide) fun env hc x hF hN hC => ?_
  replace hC := hC.mono fun v h => h _ List.mem_cons_self
  have h1 : -1 + E.fn "u" [x] ≠ 0 := by
    have := hC.self_of_nhds
    simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation] using this.2.ne'
  simp only [rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction, rubi07_02_06Rule022ArccoshOfFunctionReduction, predicateConditionsOnFunctions, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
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
  have hu' := hN.mono fun _ h => h.1
  obtain ⟨k1, k3⟩ := rd.derivative_head_defined_and_eq_at hu' ((dd _).1 hc.1.2 x (hN.mono fun _ h => ⟨h.1, h⟩))
  have k2 := And.intro k3 hu'
  obtain ⟨hr1, hr2, hr3⟩ := cc.root _ hf
  have h0 := mul_ne_zero (L.root_ne_zero hr1 h1) (L.root_ne_zero hr2 hr3)
  refine ⟨⟨k1, ⟨⟨⟨hu, hr1⟩, hu, hr2⟩, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FunctionHasDerivativeAt.arccosh cc hf h1 rfl⟩, ?_⟩
  ring

theorem rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_differentiableHeadHasItsMeaning {E : HeadInterpretation ℝ} (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E))
    (dn : NonconstantHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction.conditions
      rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction.body [(.app2 .add (.int (-1)) (.fn "u" (.args [.var "x"])))] := by
  intro env hc t ht
  have h3 : ∀ v, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v)
      rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction.body → E.fnDefined "u" [v] := fun v h => by
    simp [rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction, rubi07_02_06Rule022ArccoshOfFunctionReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at h
    first | exact h.1 | exact h.2.1
  have ht' := ht
  simp [rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction, rubi07_02_06Rule022ArccoshOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments,
    Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, dd _, dn _] at hc ht'
  obtain ⟨⟨-, d⟩, -, n⟩ := hc
  obtain ⟨l1, l2⟩ := ht'
  have D : ∀ᶠ v in 𝓝 t, ContinuousAt (fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v]) v := by
    filter_upwards [eventually_eventually_nhds.2 l1, eventually_eventually_nhds.2 l2] with v l1 l2
    exact (d v l1 l2).continuousAt
  have N := Filter.not_eventually.2 (n t l1 l2)
  refine ((frequently_lt (a := 1) D (l2.mono fun _ h => h) N).and_eventually
    (eventually_eventually_nhds.2 ht)).mono fun s hs =>
    (hs.1.and hs.2).mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨hv.2, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  have h3 := (h3 v hv.2)
  refine ⟨by simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation] using h3, ?_⟩
  have h4 := hv.1
  simp [evalWithPowers, evalArgumentsWithPowers]
  exact h4

theorem rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction.heads
    rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable,
      Heads.nonconstant, Heads.nonconstantSymbol], fun E hE =>
    have dd := differentiableHeadHasItsMeaning_real (by simp [rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction.heads]) hE
    ⟨(rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_differentiableHeadHasItsMeaning dd (nonconstantHeadHasItsMeaning_real (by simp [rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction.heads]) hE)).branchCutsLeaveAPoint,
      rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction_holds_real_with_heads_aux (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)
        (derivativeHeadHasItsMeaning_real (by simp [rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction.heads]) hE) dd⟩⟩

/-- No interval is left out. -/
theorem rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction_branch_cuts_thin_real : rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction.OffCutThinReal rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction.heads := fun _ hE =>
  rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_differentiableHeadHasItsMeaning (differentiableHeadHasItsMeaning_real (by simp [rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction.heads]) hE)
    (nonconstantHeadHasItsMeaning_real (by simp [rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction.heads]) hE)

/-- `rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction` over ℝ, off the end points of the domain of `arccosh`, where the inner function is
differentiable and not constant. -/
def rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction : CalculusRule := {rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction with
  id := rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), .app1 .arccosh (.fn "u" (.args [.var "x"])))]
  offCutReal := [(.app2 .add (.int (-1)) (.fn "u" (.args [.var "x"])))]}

noncomputable def rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction_holds_real_with_heads_aux {E : HeadInterpretation ℝ} (L : InterpretationLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E))
    (cc : ArccoshDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E))
    (rd : DerivativeHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction.conditions
      (undefinedOnBranchCutsOf rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction.body [(.app2 .add (.int (-1)) (.fn "u" (.args [.var "x"])))])
        rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction.result rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction.integrals := by
  refine L.reduction_near_cut (derivative% rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction) rfl
      (by decide) fun env hc x hF hN hC => ?_
  replace hC := hC.mono fun v h => h _ List.mem_cons_self
  have h1 : -1 + E.fn "u" [x] ≠ 0 := by
    have := hC.self_of_nhds
    simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation] using this.2.ne'
  simp only [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction, rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction, predicateConditionsOnFunctions, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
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
  have H1 := hc.1
  have H2 := hc.2.1
  have hP := hF.1
  have hF' := hF.2
  have hN' := hN.mono fun v h => h.2
  have hf := hF'.2
  have hu := hF'.1
  have hu' := hN'.mono fun _ h => h.1
  obtain ⟨k1, k3⟩ := rd.derivative_head_defined_and_eq_at hu' ((dd _).1 hc.2.2.2.2.1.2 x (hN'.mono fun _ h => ⟨h.1, h⟩))
  have k2 := And.intro k3 hu'
  obtain ⟨hr1, hr2, hr3⟩ := cc.root _ hf
  have h0 := mul_ne_zero (L.root_ne_zero hr1 h1) (L.root_ne_zero hr2 hr3)
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := (PowerExtension.realWithHeads E).pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := (PowerExtension.realWithHeads E).pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨⟨⟨hu, hr1⟩, hu, hr2⟩, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2,
      FunctionHasDerivativeAt.arccosh cc hf h1 rfl⟩, ?_⟩
  linear_combination ((PowerExtension.realWithHeads E).pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" *
      ((FieldInterpretation.real.withHeadInterpretation E).fn .arccosh) ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_differentiableHeadHasItsMeaning {E : HeadInterpretation ℝ} (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E))
    (dn : NonconstantHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction.conditions
      rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction.body [(.app2 .add (.int (-1)) (.fn "u" (.args [.var "x"])))] := by
  intro env hc t ht
  have h3 : ∀ v, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v)
      rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction.body → E.fnDefined "u" [v] := fun v h => by
    simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction, rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at h
    first | exact h.1 | exact h.2.1
  have ht' := ht
  simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction, rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments,
    Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, dd _, dn _] at hc ht'
  obtain ⟨-, -, -, -, ⟨-, d⟩, -, n⟩ := hc
  obtain ⟨-, l1, l2⟩ := ht'
  have D : ∀ᶠ v in 𝓝 t, ContinuousAt (fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v]) v := by
    filter_upwards [eventually_eventually_nhds.2 l1, eventually_eventually_nhds.2 l2] with v l1 l2
    exact (d v l1 l2).continuousAt
  have N := Filter.not_eventually.2 (n t l1 l2)
  refine ((frequently_lt (a := 1) D (l2.mono fun _ h => h) N).and_eventually
    (eventually_eventually_nhds.2 ht)).mono fun s hs =>
    (hs.1.and hs.2).mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨hv.2, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  have h3 := (h3 v hv.2)
  refine ⟨by simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation] using h3, ?_⟩
  have h4 := hv.1
  simp [evalWithPowers, evalArgumentsWithPowers]
  exact h4

theorem rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction.heads
    rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable,
      Heads.nonconstant, Heads.nonconstantSymbol], fun E hE =>
    have dd := differentiableHeadHasItsMeaning_real (by simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction.heads]) hE
    ⟨(rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_differentiableHeadHasItsMeaning dd (nonconstantHeadHasItsMeaning_real (by simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction.heads]) hE)).branchCutsLeaveAPoint,
      rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction_holds_real_with_heads_aux (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)
        (derivativeHeadHasItsMeaning_real (by simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction.heads]) hE) dd⟩⟩

/-- No interval is left out. -/
theorem rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction_branch_cuts_thin_real : rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction.OffCutThinReal rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction.heads := fun _ hE =>
  rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_differentiableHeadHasItsMeaning (differentiableHeadHasItsMeaning_real (by simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction.heads]) hE)
    (nonconstantHeadHasItsMeaning_real (by simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction.heads]) hE)

end

end OSR.Rubi
