module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules042To043AndUnreleasedRules042To043
public import OSR.Toolkit.InverseSineFunctions
public import OSR.Toolkit.OffCutThin
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: integration by parts of a product with the inverse sine of a function over ℝ

`u` is differentiable and constant on no interval, `Toolkit/InverseSineFunctions.lean`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts` over ℝ for a differentiable `u` that is constant on no interval, off the points with `u² = 1`. -/
def rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts with
  id := rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.conditions ++ innerFunctionConditions (vTimesInverseFunctionOfU .arcsin)
  offCutReal := [oneMinusUSquared]}

noncomputable def rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction_holds_real_with_heads_aux {E : HeadInterpretation ℝ} (rd : DerivativeHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E))
    (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) (dn : NonconstantHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) :
    SharedIntegralReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.conditions
      (undefinedOnBranchCutsOf rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.body [oneMinusUSquared]) rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.result rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.integrals := by
  have L := InterpretationLaws.realWithHeads E
  have ic := InverseFunctionDerivativeLaws.real_with_heads E
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin innerU))))
    (V' := derivative% {rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin innerU)))
      integrals := []})
    (C := .var "b")
    (C' := derivative% {rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts with
      result := .var "b"
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩) fun env hc t hF hN y z hz => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  replace hN := hN.mono fun v hv => definedWithPowers_and_one_sub_u_sq_ne_zero_real ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)
  have hu := hN.mono fun v hv => innerU_defined (f := .arcsin) (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv.1)
  have hS := hN.self_of_nhds.2
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hN.self_of_nhds.1
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ (undefinedOnBranchCutsOf _ _)).1, evalWithPowers_undefinedOnBranchCutsOf, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1)
    (hN.mono fun v hv => defined_vTimesInverseFunctionOfU (by decide) (by decide) (by decide) env v hv.1)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, hf⟩ := hu.self_of_nhds
  have hr := ic.arcsin_root _ hf
  have h0 := ic.root_ne_zero hr hS
  obtain ⟨o1, o2⟩ := FunctionHasDerivativeAt.arcsin ic hf hS rfl
  have e1 : 1 - (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 = 1 + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 := by ring
  have e2 : 1 + -(FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 = 1 + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 := by ring
  rw [e1] at hr h0
  have m5 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).ext.fnDefined "u" [v] := hu.mono fun _ h => h.1
  simp only [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction, rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht hz ⊢
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (simp only [e2]; ring1)
    | (simp only [e2]; tauto)
    | (simp only [e2]; push_cast; ring1)
    | exact_mod_cast hr.1
    | exact hr.2
    | exact hf.1
    | exact hf.2

theorem rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.conditions rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.body [oneMinusUSquared] :=
  branchCutsAreThin_innerU_real (f := .arcsin) (by decide) (by decide) (differentiableHeadHasItsMeaning_real (by simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads]) hE)
    (nonconstantHeadHasItsMeaning_real (by simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads]) hE) (fun _ h => h)
    (defined_vTimesInverseFunctionOfU (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE).branchCutsLeaveAPoint,
    rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction_holds_real_with_heads_aux (derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads]) hE)⟩⟩

/-- No interval is left out. -/
theorem rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real : rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.OffCutThinReal rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads := fun _ hE => rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE

/-- `rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts` over ℝ for a differentiable `u` that is constant on no interval, off the points with `u² = 1`. -/
def rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts with
  id := rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.conditions ++ innerFunctionConditions (vTimesInverseFunctionOfU .arccos)
  offCutReal := [oneMinusUSquared]}

noncomputable def rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction_holds_real_with_heads_aux {E : HeadInterpretation ℝ} (rd : DerivativeHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E))
    (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) (dn : NonconstantHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) :
    SharedIntegralReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.conditions
      (undefinedOnBranchCutsOf rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.body [oneMinusUSquared]) rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.result rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.integrals := by
  have L := InterpretationLaws.realWithHeads E
  have ic := InverseFunctionDerivativeLaws.real_with_heads E
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos innerU))))
    (V' := derivative% {rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos innerU)))
      integrals := []})
    (C := .var "b")
    (C' := derivative% {rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts with
      result := .var "b"
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hc t hF hN y z hz => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  replace hN := hN.mono fun v hv => definedWithPowers_and_one_sub_u_sq_ne_zero_real ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)
  have hu := hN.mono fun v hv => innerU_defined (f := .arccos) (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv.1)
  have hS := hN.self_of_nhds.2
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hN.self_of_nhds.1
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ (undefinedOnBranchCutsOf _ _)).1, evalWithPowers_undefinedOnBranchCutsOf, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1)
    (hN.mono fun v hv => defined_vTimesInverseFunctionOfU (by decide) (by decide) (by decide) env v hv.1)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, hf⟩ := hu.self_of_nhds
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  have h0 := ic.root_ne_zero hr hS
  obtain ⟨o1, o2⟩ := FunctionHasDerivativeAt.arccos ic hf hS rfl
  have e1 : 1 - (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 = 1 + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 := by ring
  have e2 : 1 + -(FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 = 1 + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 := by ring
  rw [e1] at hr h0
  have m5 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).ext.fnDefined "u" [v] := hu.mono fun _ h => h.1
  simp only [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction, rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht hz ⊢
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (simp only [e2]; ring1)
    | (simp only [e2]; tauto)
    | (simp only [e2]; push_cast; ring1)
    | exact_mod_cast hr.1
    | exact hr.2
    | exact hf.1
    | exact hf.2

theorem rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.conditions rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.body [oneMinusUSquared] :=
  branchCutsAreThin_innerU_real (f := .arccos) (by decide) (by decide) (differentiableHeadHasItsMeaning_real (by simp [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads]) hE)
    (nonconstantHeadHasItsMeaning_real (by simp [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads]) hE) (fun _ h => h)
    (defined_vTimesInverseFunctionOfU (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE).branchCutsLeaveAPoint,
    rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction_holds_real_with_heads_aux (derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads]) hE)⟩⟩

/-- No interval is left out. -/
theorem rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real : rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.OffCutThinReal rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads := fun _ hE => rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE

/-- `rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts` over ℝ for a differentiable `u` that is constant on no interval, off the points with `u² = 1`. -/
def rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts with
  id := rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts.conditions ++ innerFunctionConditions (vTimesInverseFunctionOfU .arcsin)
  offCutReal := [oneMinusUSquared]}

noncomputable def rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction_holds_real_with_heads_aux {E : HeadInterpretation ℝ} (rd : DerivativeHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E))
    (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) (dn : NonconstantHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) :
    SharedIntegralReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.conditions
      (undefinedOnBranchCutsOf rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.body [oneMinusUSquared]) rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.result rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.integrals := by
  have L := InterpretationLaws.realWithHeads E
  have ic := InverseFunctionDerivativeLaws.real_with_heads E
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin innerU))))
    (V' := derivative% {rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin innerU)))
      integrals := []})
    (C := .app2 .mul (.int (-1)) (.var "b"))
    (C' := derivative% {rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts with
      result := .app2 .mul (.int (-1)) (.var "b")
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hc t hF hN y z hz => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  replace hN := hN.mono fun v hv => definedWithPowers_and_one_sub_u_sq_ne_zero_real ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)
  have hu := hN.mono fun v hv => innerU_defined (f := .arcsin) (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv.1)
  have hS := hN.self_of_nhds.2
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hN.self_of_nhds.1
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ (undefinedOnBranchCutsOf _ _)).1, evalWithPowers_undefinedOnBranchCutsOf, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1)
    (hN.mono fun v hv => defined_vTimesInverseFunctionOfU (by decide) (by decide) (by decide) env v hv.1)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, hf⟩ := hu.self_of_nhds
  have hr := ic.arcsin_root _ hf
  have h0 := ic.root_ne_zero hr hS
  obtain ⟨o1, o2⟩ := FunctionHasDerivativeAt.arcsin ic hf hS rfl
  have e1 : 1 - (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 = 1 + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 := by ring
  have e2 : 1 + -(FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 = 1 + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 := by ring
  rw [e1] at hr h0
  have m5 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).ext.fnDefined "u" [v] := hu.mono fun _ h => h.1
  simp only [rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction, rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht hz ⊢
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (simp only [e2]; ring1)
    | (simp only [e2]; tauto)
    | (simp only [e2]; push_cast; ring1)
    | exact_mod_cast hr.1
    | exact hr.2
    | exact hf.1
    | exact hf.2

theorem rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.conditions rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.body [oneMinusUSquared] :=
  branchCutsAreThin_innerU_real (f := .arcsin) (by decide) (by decide) (differentiableHeadHasItsMeaning_real (by simp [rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads]) hE)
    (nonconstantHeadHasItsMeaning_real (by simp [rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads]) hE) (fun _ h => h)
    (defined_vTimesInverseFunctionOfU (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE).branchCutsLeaveAPoint,
    rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction_holds_real_with_heads_aux (derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads]) hE)⟩⟩

/-- No interval is left out. -/
theorem rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real : rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.OffCutThinReal rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction.heads := fun _ hE => rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE

/-- `rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts` over ℝ for a differentiable `u` that is constant on no interval, off the points with `u² = 1`. -/
def rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts with
  id := rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts.conditions ++ innerFunctionConditions (vTimesInverseFunctionOfU .arccos)
  offCutReal := [oneMinusUSquared]}

noncomputable def rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction_holds_real_with_heads_aux {E : HeadInterpretation ℝ} (rd : DerivativeHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E))
    (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) (dn : NonconstantHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) :
    SharedIntegralReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.conditions
      (undefinedOnBranchCutsOf rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.body [oneMinusUSquared]) rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.result rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.integrals := by
  have L := InterpretationLaws.realWithHeads E
  have ic := InverseFunctionDerivativeLaws.real_with_heads E
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos innerU))))
    (V' := derivative% {rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos innerU)))
      integrals := []})
    (C := .var "b")
    (C' := derivative% {rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts with
      result := .var "b"
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hc t hF hN y z hz => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  replace hN := hN.mono fun v hv => definedWithPowers_and_one_sub_u_sq_ne_zero_real ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)
  have hu := hN.mono fun v hv => innerU_defined (f := .arccos) (by decide) ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv.1)
  have hS := hN.self_of_nhds.2
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hN.self_of_nhds.1
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ (undefinedOnBranchCutsOf _ _)).1, evalWithPowers_undefinedOnBranchCutsOf, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1)
    (hN.mono fun v hv => defined_vTimesInverseFunctionOfU (by decide) (by decide) (by decide) env v hv.1)
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, hf⟩ := hu.self_of_nhds
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  have h0 := ic.root_ne_zero hr hS
  obtain ⟨o1, o2⟩ := FunctionHasDerivativeAt.arccos ic hf hS rfl
  have e1 : 1 - (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 = 1 + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 := by ring
  have e2 : 1 + -(FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 = 1 + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] ^ 2 := by ring
  rw [e1] at hr h0
  have m5 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).ext.fnDefined "u" [v] := hu.mono fun _ h => h.1
  simp only [rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction, rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht hz ⊢
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (simp only [e2]; ring1)
    | (simp only [e2]; tauto)
    | (simp only [e2]; push_cast; ring1)
    | exact_mod_cast hr.1
    | exact hr.2
    | exact hf.1
    | exact hf.2

theorem rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.conditions rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.body [oneMinusUSquared] :=
  branchCutsAreThin_innerU_real (f := .arccos) (by decide) (by decide) (differentiableHeadHasItsMeaning_real (by simp [rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads]) hE)
    (nonconstantHeadHasItsMeaning_real (by simp [rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads]) hE) (fun _ h => h)
    (defined_vTimesInverseFunctionOfU (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE).branchCutsLeaveAPoint,
    rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction_holds_real_with_heads_aux (derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads]) hE) (nonconstantHeadHasItsMeaning_real (by simp [rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads]) hE)⟩⟩

/-- No interval is left out. -/
theorem rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real : rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.OffCutThinReal rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction.heads := fun _ hE => rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsNonconstantFunction_branch_cuts_thin_real_of_admits hE

end

end OSR.Rubi
