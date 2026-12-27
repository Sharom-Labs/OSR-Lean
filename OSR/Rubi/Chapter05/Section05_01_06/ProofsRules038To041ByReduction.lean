module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules038To041
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.OffCutThin
import Mathlib.Data.String.Basic

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: rules for `arcsin(u)` and `arccos(u)` over ℝ, inside the domain (core v2 layout, docs/core-v2.md)

The conditions are on `u + 0 f(u)`, which is `u` where the integrand has a value. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi05_01_06Rule038ArcsinOfFunctionReduction` over ℝ, off the end points of the domain of `arcsin`, where the inner function is
differentiable and not constant. -/
def rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction : CalculusRule := {rubi05_01_06Rule038ArcsinOfFunctionReduction with
  id := rubi05_01_06Rule038ArcsinOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi05_01_06Rule038ArcsinOfFunctionReduction.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), .app1 .arcsin (.fn "u" (.args [.var "x"])))]
  offCutReal := [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))]}

noncomputable def rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction_holds_real_with_heads_aux {E : HeadInterpretation ℝ} (L : InterpretationLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E))
    (ic : InverseFunctionDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E))
    (rd : DerivativeHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction.conditions
      (undefinedOnBranchCutsOf rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction.body [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))])
        rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction.result rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction.integrals := by
  refine L.reduction_near_cut (derivative% rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction) rfl
      (by decide) fun env hc x hF hN hC => ?_
  replace hC := hC.mono fun v h => h _ List.mem_cons_self
  have h1 : 1 - E.fn "u" [x] ^ 2 ≠ 0 := by
    have h1 := hC.self_of_nhds.2.ne'
    simp [evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads] at h1
    exact fun h => h1 (by linear_combination h)
  simp only [rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction, rubi05_01_06Rule038ArcsinOfFunctionReduction, predicateConditionsOnFunctions, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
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
  have hr := ic.arcsin_root _ hf
  have he1 : 1 + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x] ^ 2 = 1 - (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x] ^ 2 := by ring
  have h0 := L.root_ne_zero hr h1
  rw [he1]
  refine ⟨⟨k1, ⟨⟨hu, hr⟩, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FunctionHasDerivativeAt.arcsin ic hf h1 rfl⟩, ?_⟩
  simp only [← sub_eq_add_neg]
  ring

theorem rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_differentiableHeadHasItsMeaning {E : HeadInterpretation ℝ} (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E))
    (dn : NonconstantHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction.conditions
      rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction.body [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))] := by
  intro env hc t ht
  have h3 : ∀ v, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v)
      rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction.body → E.fnDefined "u" [v] := fun v h => by
    simp [rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction, rubi05_01_06Rule038ArcsinOfFunctionReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at h
    first | exact h.1 | exact h.2.1
  have ht' := ht
  simp [rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction, rubi05_01_06Rule038ArcsinOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments,
    Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, dd _, dn _] at hc ht'
  obtain ⟨⟨-, d⟩, -, n⟩ := hc
  obtain ⟨l1, l2⟩ := ht'
  have D : ∀ᶠ v in 𝓝 t, ContinuousAt (fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v]) v := by
    filter_upwards [eventually_eventually_nhds.2 l1, eventually_eventually_nhds.2 l2] with v l1 l2
    exact (d v l1 l2).continuousAt
  have N := Filter.not_eventually.2 (n t l1 l2)
  refine ((frequently_mem_Ioo (a := -1) (b := 1) (by norm_num) D
    (l2.mono fun _ h => h) N).and_eventually (eventually_eventually_nhds.2 ht)).mono fun s hs =>
    (hs.1.and hs.2).mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨hv.2, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  have h3 := (h3 v hv.2)
  refine ⟨by simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation] using h3, ?_⟩
  have h4 : -1 < E.fn "u" [v] ∧ E.fn "u" [v] < 1 := hv.1
  have h5 : 0 < 1 - E.fn "u" [v] ^ 2 := by nlinarith [h4.1, h4.2]
  refine h5.trans_eq ?_
  simp [evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, sub_eq_add_neg]

theorem rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction.heads
    rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable,
      Heads.nonconstant, Heads.nonconstantSymbol], fun E hE =>
    have dd := differentiableHeadHasItsMeaning_real (by simp [rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction.heads]) hE
    ⟨(rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_differentiableHeadHasItsMeaning dd (nonconstantHeadHasItsMeaning_real (by simp [rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction.heads]) hE)).branchCutsLeaveAPoint,
      rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction_holds_real_with_heads_aux (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
        (derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction.heads]) hE) dd⟩⟩

/-- No interval is left out. -/
theorem rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction_branch_cuts_thin_real : rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction.OffCutThinReal rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction.heads := fun _ hE =>
  rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_differentiableHeadHasItsMeaning (differentiableHeadHasItsMeaning_real (by simp [rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction.heads]) hE)
    (nonconstantHeadHasItsMeaning_real (by simp [rubi05_01_06Rule038ArcsinOfFunctionReductionNonconstantFunction.heads]) hE)

/-- `rubi05_01_06Rule039ArccosOfFunctionReduction` over ℝ, off the end points of the domain of `arccos`, where the inner function is
differentiable and not constant. -/
def rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction : CalculusRule := {rubi05_01_06Rule039ArccosOfFunctionReduction with
  id := rubi05_01_06Rule039ArccosOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi05_01_06Rule039ArccosOfFunctionReduction.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), .app1 .arccos (.fn "u" (.args [.var "x"])))]
  offCutReal := [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))]}

noncomputable def rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction_holds_real_with_heads_aux {E : HeadInterpretation ℝ} (L : InterpretationLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E))
    (ic : InverseFunctionDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E))
    (rd : DerivativeHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction.conditions
      (undefinedOnBranchCutsOf rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction.body [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))])
        rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction.result rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction.integrals := by
  refine L.reduction_near_cut (derivative% rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction) rfl
      (by decide) fun env hc x hF hN hC => ?_
  replace hC := hC.mono fun v h => h _ List.mem_cons_self
  have h1 : 1 - E.fn "u" [x] ^ 2 ≠ 0 := by
    have h1 := hC.self_of_nhds.2.ne'
    simp [evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads] at h1
    exact fun h => h1 (by linear_combination h)
  simp only [rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction, rubi05_01_06Rule039ArccosOfFunctionReduction, predicateConditionsOnFunctions, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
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
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  have he1 : 1 + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x] ^ 2 = 1 - (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x] ^ 2 := by ring
  have h0 := L.root_ne_zero hr h1
  rw [he1]
  refine ⟨⟨k1, ⟨⟨hu, hr⟩, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FunctionHasDerivativeAt.arccos ic hf h1 rfl⟩, ?_⟩
  simp only [← sub_eq_add_neg]
  ring

theorem rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_differentiableHeadHasItsMeaning {E : HeadInterpretation ℝ} (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E))
    (dn : NonconstantHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction.conditions
      rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction.body [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))] := by
  intro env hc t ht
  have h3 : ∀ v, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v)
      rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction.body → E.fnDefined "u" [v] := fun v h => by
    simp [rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction, rubi05_01_06Rule039ArccosOfFunctionReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at h
    first | exact h.1 | exact h.2.1
  have ht' := ht
  simp [rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction, rubi05_01_06Rule039ArccosOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments,
    Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, dd _, dn _] at hc ht'
  obtain ⟨⟨-, d⟩, -, n⟩ := hc
  obtain ⟨l1, l2⟩ := ht'
  have D : ∀ᶠ v in 𝓝 t, ContinuousAt (fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v]) v := by
    filter_upwards [eventually_eventually_nhds.2 l1, eventually_eventually_nhds.2 l2] with v l1 l2
    exact (d v l1 l2).continuousAt
  have N := Filter.not_eventually.2 (n t l1 l2)
  refine ((frequently_mem_Ioo (a := -1) (b := 1) (by norm_num) D
    (l2.mono fun _ h => h) N).and_eventually (eventually_eventually_nhds.2 ht)).mono fun s hs =>
    (hs.1.and hs.2).mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨hv.2, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  have h3 := (h3 v hv.2)
  refine ⟨by simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation] using h3, ?_⟩
  have h4 : -1 < E.fn "u" [v] ∧ E.fn "u" [v] < 1 := hv.1
  have h5 : 0 < 1 - E.fn "u" [v] ^ 2 := by nlinarith [h4.1, h4.2]
  refine h5.trans_eq ?_
  simp [evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, sub_eq_add_neg]

theorem rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction.heads
    rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable,
      Heads.nonconstant, Heads.nonconstantSymbol], fun E hE =>
    have dd := differentiableHeadHasItsMeaning_real (by simp [rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction.heads]) hE
    ⟨(rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_differentiableHeadHasItsMeaning dd (nonconstantHeadHasItsMeaning_real (by simp [rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction.heads]) hE)).branchCutsLeaveAPoint,
      rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction_holds_real_with_heads_aux (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
        (derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction.heads]) hE) dd⟩⟩

/-- No interval is left out. -/
theorem rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction_branch_cuts_thin_real : rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction.OffCutThinReal rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction.heads := fun _ hE =>
  rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_differentiableHeadHasItsMeaning (differentiableHeadHasItsMeaning_real (by simp [rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction.heads]) hE)
    (nonconstantHeadHasItsMeaning_real (by simp [rubi05_01_06Rule039ArccosOfFunctionReductionNonconstantFunction.heads]) hE)

/-- `rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction` over ℝ, off the end points of the domain of `arcsin`, where the inner function is
differentiable and not constant. -/
def rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction : CalculusRule := {rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction with
  id := rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), .app1 .arcsin (.fn "u" (.args [.var "x"])))]
  offCutReal := [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))]}

noncomputable def rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction_holds_real_with_heads_aux {E : HeadInterpretation ℝ} (L : InterpretationLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E))
    (ic : InverseFunctionDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E))
    (rd : DerivativeHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction.conditions
      (undefinedOnBranchCutsOf rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction.body [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))])
        rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction.result rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction.integrals := by
  refine L.reduction_near_cut (derivative% rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction) rfl
      (by decide) fun env hc x hF hN hC => ?_
  replace hC := hC.mono fun v h => h _ List.mem_cons_self
  have h1 : 1 - E.fn "u" [x] ^ 2 ≠ 0 := by
    have h1 := hC.self_of_nhds.2.ne'
    simp [evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads] at h1
    exact fun h => h1 (by linear_combination h)
  simp only [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction, rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction, predicateConditionsOnFunctions, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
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
  have hr := ic.arcsin_root _ hf
  have he1 : 1 + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x] ^ 2 = 1 - (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x] ^ 2 := by ring
  have h0 := L.root_ne_zero hr h1
  rw [he1]
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := (PowerExtension.realWithHeads E).pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := (PowerExtension.realWithHeads E).pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨⟨hu, hr⟩, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2, FunctionHasDerivativeAt.arcsin ic hf
      h1 rfl⟩, ?_⟩
  simp only [← sub_eq_add_neg]
  linear_combination ((PowerExtension.realWithHeads E).pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" * ((FieldInterpretation.real.withHeadInterpretation E).fn .arcsin)
      ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_differentiableHeadHasItsMeaning {E : HeadInterpretation ℝ} (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E))
    (dn : NonconstantHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction.conditions
      rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction.body [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))] := by
  intro env hc t ht
  have h3 : ∀ v, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v)
      rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction.body → E.fnDefined "u" [v] := fun v h => by
    simp [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction, rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at h
    first | exact h.1 | exact h.2.1
  have ht' := ht
  simp [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction, rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments,
    Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, dd _, dn _] at hc ht'
  obtain ⟨-, -, -, -, ⟨-, d⟩, -, n⟩ := hc
  obtain ⟨-, l1, l2⟩ := ht'
  have D : ∀ᶠ v in 𝓝 t, ContinuousAt (fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v]) v := by
    filter_upwards [eventually_eventually_nhds.2 l1, eventually_eventually_nhds.2 l2] with v l1 l2
    exact (d v l1 l2).continuousAt
  have N := Filter.not_eventually.2 (n t l1 l2)
  refine ((frequently_mem_Ioo (a := -1) (b := 1) (by norm_num) D
    (l2.mono fun _ h => h) N).and_eventually (eventually_eventually_nhds.2 ht)).mono fun s hs =>
    (hs.1.and hs.2).mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨hv.2, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  have h3 := (h3 v hv.2)
  refine ⟨by simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation] using h3, ?_⟩
  have h4 : -1 < E.fn "u" [v] ∧ E.fn "u" [v] < 1 := hv.1
  have h5 : 0 < 1 - E.fn "u" [v] ^ 2 := by nlinarith [h4.1, h4.2]
  refine h5.trans_eq ?_
  simp [evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, sub_eq_add_neg]

theorem rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction.heads
    rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable,
      Heads.nonconstant, Heads.nonconstantSymbol], fun E hE =>
    have dd := differentiableHeadHasItsMeaning_real (by simp [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction.heads]) hE
    ⟨(rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_differentiableHeadHasItsMeaning dd (nonconstantHeadHasItsMeaning_real (by simp [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction.heads]) hE)).branchCutsLeaveAPoint,
      rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction_holds_real_with_heads_aux (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
        (derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction.heads]) hE) dd⟩⟩

/-- No interval is left out. -/
theorem rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction_branch_cuts_thin_real : rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction.OffCutThinReal rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction.heads := fun _ hE =>
  rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_differentiableHeadHasItsMeaning (differentiableHeadHasItsMeaning_real (by simp [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction.heads]) hE)
    (nonconstantHeadHasItsMeaning_real (by simp [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionNonconstantFunction.heads]) hE)

/-- `rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction` over ℝ, off the end points of the domain of `arccos`, where the inner function is
differentiable and not constant. -/
def rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction : CalculusRule := {rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction with
  id := rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), .app1 .arccos (.fn "u" (.args [.var "x"])))]
  offCutReal := [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))]}

noncomputable def rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction_holds_real_with_heads_aux {E : HeadInterpretation ℝ} (L : InterpretationLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E))
    (ic : InverseFunctionDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E))
    (rd : DerivativeHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction.conditions
      (undefinedOnBranchCutsOf rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction.body [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))])
        rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction.result rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction.integrals := by
  refine L.reduction_near_cut (derivative% rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction) rfl
      (by decide) fun env hc x hF hN hC => ?_
  replace hC := hC.mono fun v h => h _ List.mem_cons_self
  have h1 : 1 - E.fn "u" [x] ^ 2 ≠ 0 := by
    have h1 := hC.self_of_nhds.2.ne'
    simp [evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads] at h1
    exact fun h => h1 (by linear_combination h)
  simp only [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction, rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction, predicateConditionsOnFunctions, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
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
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  have he1 : 1 + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x] ^ 2 = 1 - (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x] ^ 2 := by ring
  have h0 := L.root_ne_zero hr h1
  rw [he1]
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := (PowerExtension.realWithHeads E).pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := (PowerExtension.realWithHeads E).pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨⟨hu, hr⟩, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2, FunctionHasDerivativeAt.arccos ic hf
      h1 rfl⟩, ?_⟩
  simp only [← sub_eq_add_neg]
  linear_combination ((PowerExtension.realWithHeads E).pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" * ((FieldInterpretation.real.withHeadInterpretation E).fn .arccos)
      ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_differentiableHeadHasItsMeaning {E : HeadInterpretation ℝ} (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E))
    (dn : NonconstantHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction.conditions
      rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction.body [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))] := by
  intro env hc t ht
  have h3 : ∀ v, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v)
      rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction.body → E.fnDefined "u" [v] := fun v h => by
    simp [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction, rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at h
    first | exact h.1 | exact h.2.1
  have ht' := ht
  simp [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction, rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments,
    Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, dd _, dn _] at hc ht'
  obtain ⟨-, -, -, -, ⟨-, d⟩, -, n⟩ := hc
  obtain ⟨-, l1, l2⟩ := ht'
  have D : ∀ᶠ v in 𝓝 t, ContinuousAt (fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v]) v := by
    filter_upwards [eventually_eventually_nhds.2 l1, eventually_eventually_nhds.2 l2] with v l1 l2
    exact (d v l1 l2).continuousAt
  have N := Filter.not_eventually.2 (n t l1 l2)
  refine ((frequently_mem_Ioo (a := -1) (b := 1) (by norm_num) D
    (l2.mono fun _ h => h) N).and_eventually (eventually_eventually_nhds.2 ht)).mono fun s hs =>
    (hs.1.and hs.2).mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨hv.2, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  have h3 := (h3 v hv.2)
  refine ⟨by simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation] using h3, ?_⟩
  have h4 : -1 < E.fn "u" [v] ∧ E.fn "u" [v] < 1 := hv.1
  have h5 : 0 < 1 - E.fn "u" [v] ^ 2 := by nlinarith [h4.1, h4.2]
  refine h5.trans_eq ?_
  simp [evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, sub_eq_add_neg]

theorem rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction.heads
    rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction.heads, Heads.derivative, Heads.differentiable,
      Heads.nonconstant, Heads.nonconstantSymbol], fun E hE =>
    have dd := differentiableHeadHasItsMeaning_real (by simp [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction.heads]) hE
    ⟨(rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_differentiableHeadHasItsMeaning dd (nonconstantHeadHasItsMeaning_real (by simp [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction.heads]) hE)).branchCutsLeaveAPoint,
      rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction_holds_real_with_heads_aux (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
        (derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction.heads]) hE) dd⟩⟩

/-- No interval is left out. -/
theorem rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction_branch_cuts_thin_real : rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction.OffCutThinReal rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction.heads := fun _ hE =>
  rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction_branch_cuts_thin_real_of_differentiableHeadHasItsMeaning (differentiableHeadHasItsMeaning_real (by simp [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction.heads]) hE)
    (nonconstantHeadHasItsMeaning_real (by simp [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionNonconstantFunction.heads]) hE)

end

end OSR.Rubi
