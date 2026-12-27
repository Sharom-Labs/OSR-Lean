module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules051To072AndUnreleasedRules071To072
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SharedIntegrals
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: proofs by parts with an arbitrary inner function (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts` where the inner function is differentiable. -/
def rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts with
  id := rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctanh (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (hi : HasDifferentiableInverseOn (I.fn .arctanh) (I.fnDefined .arctanh))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.conditions rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.body
        rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.result rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2"))))
    (T' := derivative% {rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction, rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ (I.fnDefined .arctanh) (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arctanh) (I.ext.fn "u" [x]) := by tauto
  obtain ⟨s, o⟩ := FunctionHasDerivativeAt.arctanh ic hf rfl
  have h0 : 1 + -1 * I.ext.fn "u" [x] ^ 2 ≠ 0 := fun h => ic.arctanh_ne _ hf (by
      linear_combination h)
  have k3 := k1.1
  have k4 := k1.2
  try have k5 := k2.1
  try have k6 := k2.2
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1

/-- The condition of `rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction` is exact: if `rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts` holds, so does the condition. -/
theorem rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.conditions rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.body rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.result rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctanh (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctanh (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine (conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents K rfl).2 ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := exists_second_integrand_defined_of_shared_reduction H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arctanh) (I.ext.fn "u" [t]) := by tauto
  exact (ic.arctanh _ hf).differentiableAt.comp t hu

theorem rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.heads
    rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)  (.arctanh_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

theorem rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.heads
    rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)  (.arctanh_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_07Rule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

/-- `rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts` where the inner function is differentiable. -/
def rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts with
  id := rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn
      "v" (.args [(.var "x")]))))]) (.args [])]}

noncomputable def rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (hi : HasDifferentiableInverseOn (I.fn .arctanh) (I.fnDefined .arctanh))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.conditions rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.body
        rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.result rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
    (V' := derivative% {rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.fn "u"
          (.args [(.var "x")])) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2"))))
    (T' := derivative% {rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction, rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow] at hc hF hN hz ⊢
  have e0 : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simp only [e0, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_one] at hc
  have hN' : ∀ᶠ v in 𝓝 x, (I.ext.fnDefined "u" [v] ∧ I.ext.fn "u" [v] ≠ 0) ∧ (I.fnDefined
      .arctanh) (I.ext.fn "u" [v])⁻¹ :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.hasDerivAt_unknown_of_differentiableAt_comp_inv hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arctanh) ((I.ext.fn "u" [x])⁻¹) := by tauto
  obtain ⟨s, o⟩ := FunctionHasDerivativeAt.arctanh ic hf rfl
  have hu0 : I.ext.fn "u" [x] ≠ 0 := by tauto
  have h0 : 1 + -1 * I.ext.fn "u" [x] ^ 2 ≠ 0 := by
    intro h
    refine (show 1 - (I.ext.fn "u" [x])⁻¹ ^ 2 ≠ 0 from ic.arctanh_ne _ hf) ?_
    field_simp
    linear_combination -1 * h
  have e1 : (1 + -(I.ext.fn "u" [x])⁻¹ ^ 2)⁻¹ * (-1 * (I.ext.fn "u" [x] ^ 2)⁻¹) = (1 + -1 *
      I.ext.fn "u" [x] ^ 2)⁻¹ := by
    have h1 : I.ext.fn "u" [x] ^ 2 - 1 ≠ 0 := fun h => h0 (by linear_combination -1 * h)
    rw [show 1 + -(I.ext.fn "u" [x])⁻¹ ^ 2 = (I.ext.fn "u" [x] ^ 2 - 1) * (I.ext.fn "u" [x] ^ 2)⁻¹
        by
      field_simp
      try ring, show 1 + -1 * I.ext.fn "u" [x] ^ 2 = -(I.ext.fn "u" [x] ^ 2 - 1) by ring]
    field_simp
  have k3 := k1.1
  have k4 := k1.2
  try have k5 := k2.1
  try have k6 := k2.2
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | linear_combination env "b" * y * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u"
        [v]] [x] * e1

/-- The condition of `rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction` is exact: if `rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts` holds, so does the condition. -/
theorem rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.conditions rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.body rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.result rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctanh (.pow (.fn "u" (.args
        [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctanh (.pow
        (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
        "x")]))))]) (.args [])) := by
  refine (conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents K rfl).2 ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := exists_second_integrand_defined_of_shared_reduction H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
        K.pow_neg_one, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, rd.dom, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arctanh) (I.ext.fn "u" [t])⁻¹ := by tauto
  exact (ic.arctanh _ hf).differentiableAt.comp t (hu.fun_inv (by tauto))

theorem rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.heads
    rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)  (.arctanh_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

theorem rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.heads
    rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)  (.arctanh_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_07Rule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

/-- `rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts` where the inner function is differentiable. -/
def rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts with
  id := rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctanh (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (hi : HasDifferentiableInverseOn (I.fn .arctanh) (I.fnDefined .arctanh))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.conditions
        rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.body rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.result
        rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2")))
    (T' := derivative% {rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction, rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold,
      ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ (I.fnDefined .arctanh) (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arctanh) (I.ext.fn "u" [x]) := by tauto
  obtain ⟨s, o⟩ := FunctionHasDerivativeAt.arctanh ic hf rfl
  have h0 : 1 + -1 * I.ext.fn "u" [x] ^ 2 ≠ 0 := fun h => ic.arctanh_ne _ hf (by
      linear_combination h)
  have k3 := k1.1
  have k4 := k1.2
  try have k5 := k2.1
  try have k6 := k2.2
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1

/-- The condition of `rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction` is exact: if `rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts` holds, so does the
    condition. -/
theorem rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts.conditions rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts.body rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts.result
        rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctanh (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctanh (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine (conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents K rfl).2 ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := exists_second_integrand_defined_of_shared_reduction H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
          DefinedWithPowers,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arctanh) (I.ext.fn "u" [t]) := by tauto
  exact (ic.arctanh _ hf).differentiableAt.comp t hu

theorem rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.heads rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)  (.arctanh_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

theorem rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.heads rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)  (.arctanh_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_07UnreleasedRule071FunctionTimesLinearInArctanhOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

/-- `rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts` where the inner function is differentiable. -/
def rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts with
  id := rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn
      "v" (.args [(.var "x")]))))]) (.args [])]}

noncomputable def rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (hi : HasDifferentiableInverseOn (I.fn .arctanh) (I.fnDefined .arctanh))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.conditions
        rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.body rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.result
        rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
    (V' := derivative% {rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.fn "u"
          (.args [(.var "x")])) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2")))
    (T' := derivative% {rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction, rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold,
      ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow] at hc hF hN hz ⊢
  have e0 : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simp only [e0, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_one] at hc
  have hN' : ∀ᶠ v in 𝓝 x, (I.ext.fnDefined "u" [v] ∧ I.ext.fn "u" [v] ≠ 0) ∧ (I.fnDefined
      .arctanh) (I.ext.fn "u" [v])⁻¹ :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.hasDerivAt_unknown_of_differentiableAt_comp_inv hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arctanh) ((I.ext.fn "u" [x])⁻¹) := by tauto
  obtain ⟨s, o⟩ := FunctionHasDerivativeAt.arctanh ic hf rfl
  have hu0 : I.ext.fn "u" [x] ≠ 0 := by tauto
  have h0 : 1 + -1 * I.ext.fn "u" [x] ^ 2 ≠ 0 := by
    intro h
    refine (show 1 - (I.ext.fn "u" [x])⁻¹ ^ 2 ≠ 0 from ic.arctanh_ne _ hf) ?_
    field_simp
    linear_combination -1 * h
  have e1 : (1 + -(I.ext.fn "u" [x])⁻¹ ^ 2)⁻¹ * (-1 * (I.ext.fn "u" [x] ^ 2)⁻¹) = (1 + -1 *
      I.ext.fn "u" [x] ^ 2)⁻¹ := by
    have h1 : I.ext.fn "u" [x] ^ 2 - 1 ≠ 0 := fun h => h0 (by linear_combination -1 * h)
    rw [show 1 + -(I.ext.fn "u" [x])⁻¹ ^ 2 = (I.ext.fn "u" [x] ^ 2 - 1) * (I.ext.fn "u" [x] ^ 2)⁻¹
        by
      field_simp
      try ring, show 1 + -1 * I.ext.fn "u" [x] ^ 2 = -(I.ext.fn "u" [x] ^ 2 - 1) by ring]
    field_simp
  have k3 := k1.1
  have k4 := k1.2
  try have k5 := k2.1
  try have k6 := k2.2
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | linear_combination env "b" * y * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u"
        [v]] [x] * e1

/-- The condition of `rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction` is exact: if `rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts` holds, so does the
    condition. -/
theorem rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts.conditions rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts.body rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts.result
        rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctanh (.pow (.fn "u" (.args
        [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctanh (.pow
        (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
        "x")]))))]) (.args [])) := by
  refine (conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents K rfl).2 ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := exists_second_integrand_defined_of_shared_reduction H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
          DefinedWithPowers,
        K.pow_neg_one, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, rd.dom, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arctanh) (I.ext.fn "u" [t])⁻¹ := by tauto
  exact (ic.arctanh _ hf).differentiableAt.comp t (hu.fun_inv (by tauto))

theorem rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.heads rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)  (.arctanh_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

theorem rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.heads rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)  (.arctanh_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_07UnreleasedRule072FunctionTimesLinearInArccothOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

end

end OSR.Rubi
