module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules003To079AndUnreleasedRules076To079
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.ThreeIntegrals
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SharedIntegrals
import OSR.Toolkit.ThreeIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: proofs by parts with an arbitrary inner function (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts` where the inner function is differentiable. -/
def rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts with
  id := rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn
      "v" (.args [(.var "x")]))))]) (.args [])]}

noncomputable def rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I)
    (hi : HasDifferentiableInverseOn I.arctan I.arctanDefined)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction.conditions rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction.body
        rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction.result rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
    (V' := derivative% {rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.fn "u" (.args
          [(.var "x")])) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.var "b") (.var "I2")))
    (T' := derivative% {rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts with
      result := (.app2 .mul (.var "b") (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction, rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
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
  have hN' : ∀ᶠ v in 𝓝 x, (I.ext.fnDefined "u" [v] ∧ I.ext.fn "u" [v] ≠ 0) ∧ I.arctanDefined
      (I.ext.fn "u" [v])⁻¹ :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.hasDerivAt_unknown_of_differentiableAt_comp_inv hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : I.arctanDefined ((I.ext.fn "u" [x])⁻¹) := by tauto
  obtain ⟨s, o⟩ := FunctionHasDerivativeAt.arctan ac hf rfl
  have hu0 : I.ext.fn "u" [x] ≠ 0 := by tauto
  have h0 : 1 + I.ext.fn "u" [x] ^ 2 ≠ 0 := by
    intro h
    refine (show 1 + (I.ext.fn "u" [x])⁻¹ ^ 2 ≠ 0 from ac.ne _ hf) ?_
    field_simp
    linear_combination h
  have e1 : (1 + (I.ext.fn "u" [x])⁻¹ ^ 2)⁻¹ * (-1 * (I.ext.fn "u" [x] ^ 2)⁻¹) = -1 * (1 +
      I.ext.fn "u" [x] ^ 2)⁻¹ := by
    have h1 : I.ext.fn "u" [x] ^ 2 + 1 ≠ 0 := fun h => h0 (by linear_combination h)
    rw [show 1 + (I.ext.fn "u" [x])⁻¹ ^ 2 = (I.ext.fn "u" [x] ^ 2 + 1) * (I.ext.fn "u" [x] ^ 2)⁻¹ by
      field_simp
      try ring, show 1 + I.ext.fn "u" [x] ^ 2 = (I.ext.fn "u" [x] ^ 2 + 1) by ring]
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

/-- The condition of `rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction` is exact: if `rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts` holds, so does the condition. -/
theorem rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (ac : ArctanDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.conditions rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.body rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.result rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctan (.pow (.fn "u" (.args
        [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctan (.pow
        (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
        "x")]))))]) (.args [])) := by
  refine (conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents K rfl).2 ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := exists_second_integrand_defined_of_shared_reduction H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
        K.pow_neg_one, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, rd.dom, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : I.arctanDefined (I.ext.fn "u" [t])⁻¹ := by tauto
  exact (ac.arctan _ hf).differentiableAt.comp t (hu.fun_inv (by tauto))

theorem rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction.heads
    rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)  (.arctan_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

/-- `rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts` where the inner function is differentiable. -/
def rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts with
  id := rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctan (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I)
    (hi : HasDifferentiableInverseOn I.arctan I.arctanDefined)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction.conditions
        rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction.body rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction.result
        rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2")))
    (T' := derivative% {rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction, rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold,
      ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ I.arctanDefined (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : I.arctanDefined (I.ext.fn "u" [x]) := by tauto
  obtain ⟨s, o⟩ := FunctionHasDerivativeAt.arctan ac hf rfl
  have h0 : 1 + I.ext.fn "u" [x] ^ 2 ≠ 0 := fun h => ac.ne _ hf (by linear_combination h)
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

/-- The condition of `rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction` is exact: if `rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts` holds, so does the
    condition. -/
theorem rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (ac : ArctanDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts.conditions rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts.body rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts.result
        rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctan (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctan (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine (conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents K rfl).2 ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := exists_second_integrand_defined_of_shared_reduction H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
          DefinedWithPowers,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : I.arctanDefined (I.ext.fn "u" [t]) := by tauto
  exact (ac.arctan _ hf).differentiableAt.comp t hu

theorem rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction.heads rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)  (.arctan_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

/-- `rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts` where the inner function is differentiable. -/
def rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts with
  id := rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn
      "v" (.args [(.var "x")]))))]) (.args [])]}

noncomputable def rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I)
    (hi : HasDifferentiableInverseOn I.arctan I.arctanDefined)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction.conditions
        rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction.body rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction.result
        rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
    (V' := derivative% {rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.fn "u" (.args
          [(.var "x")])) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.var "b") (.var "I2")))
    (T' := derivative% {rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts with
      result := (.app2 .mul (.var "b") (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction, rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold,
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
  have hN' : ∀ᶠ v in 𝓝 x, (I.ext.fnDefined "u" [v] ∧ I.ext.fn "u" [v] ≠ 0) ∧ I.arctanDefined
      (I.ext.fn "u" [v])⁻¹ :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.hasDerivAt_unknown_of_differentiableAt_comp_inv hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : I.arctanDefined ((I.ext.fn "u" [x])⁻¹) := by tauto
  obtain ⟨s, o⟩ := FunctionHasDerivativeAt.arctan ac hf rfl
  have hu0 : I.ext.fn "u" [x] ≠ 0 := by tauto
  have h0 : 1 + I.ext.fn "u" [x] ^ 2 ≠ 0 := by
    intro h
    refine (show 1 + (I.ext.fn "u" [x])⁻¹ ^ 2 ≠ 0 from ac.ne _ hf) ?_
    field_simp
    linear_combination h
  have e1 : (1 + (I.ext.fn "u" [x])⁻¹ ^ 2)⁻¹ * (-1 * (I.ext.fn "u" [x] ^ 2)⁻¹) = -1 * (1 +
      I.ext.fn "u" [x] ^ 2)⁻¹ := by
    have h1 : I.ext.fn "u" [x] ^ 2 + 1 ≠ 0 := fun h => h0 (by linear_combination h)
    rw [show 1 + (I.ext.fn "u" [x])⁻¹ ^ 2 = (I.ext.fn "u" [x] ^ 2 + 1) * (I.ext.fn "u" [x] ^ 2)⁻¹ by
      field_simp
      try ring, show 1 + I.ext.fn "u" [x] ^ 2 = (I.ext.fn "u" [x] ^ 2 + 1) by ring]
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

/-- The condition of `rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction` is exact: if `rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts` holds, so does the
    condition. -/
theorem rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (ac : ArctanDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts.conditions rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts.body rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts.result
        rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctan (.pow (.fn "u" (.args
        [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctan (.pow
        (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
        "x")]))))]) (.args [])) := by
  refine (conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents K rfl).2 ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := exists_second_integrand_defined_of_shared_reduction H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
          DefinedWithPowers,
        K.pow_neg_one, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, rd.dom, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : I.arctanDefined (I.ext.fn "u" [t])⁻¹ := by tauto
  exact (ac.arctan _ hf).differentiableAt.comp t (hu.fun_inv (by tauto))

theorem rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction.heads rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)  (.arctan_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

/-- `rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts` where the two inner functions are differentiable. -/
def rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts with
  id := rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctan (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u"
      (.args [(.var "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args []), .pred
      ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var
      "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan (.fn
      "v" (.args [(.var "x")]))))))]) (.args [])]}

noncomputable def rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) (ac : ArctanDerivativeLaws I) (ha :
    HasDifferentiableInverseOn I.arctan I.arctanDefined)
    (hb : HasDifferentiableInverseOn I.ln I.lnDefined) (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.conditions rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.body
        rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.result rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.three_shared_integral_reduction_holds (V := .app2 .mul (.app1 .arctan (.fn "v" (.args [(.var "x")]))) (.app1 .ln
      (.fn "w" (.args [(.var "x")])))) (c₂ := -1) (c₃ := -1) (by decide)
    (fun ρ => by simp [exprValue, TermIsDefined]) (fun ρ => by simp [exprValue, TermIsDefined]) fun env hc x hN y => ?_
  simp only [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction, rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow] at hc hN ⊢
  have hN1 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "v" [v] ∧ I.arctanDefined (I.ext.fn "v" [v]) :=
    hN.mono fun v hv => by tauto
  have hN2 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2, -⟩ := rd.derivative_head_defined_and_eq_at_inner ha hN1 (((dd _).1 hc.1.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  obtain ⟨m1, m2, -⟩ := rd.derivative_head_defined_and_eq_at_inner hb hN2 (((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hx := hN.self_of_nhds
  have hA : I.arctanDefined (I.ext.fn "v" [x]) := by tauto
  have hB : I.lnDefined (I.ext.fn "w" [x]) := by tauto
  have dA := (ac.arctan _ hA).comp x k2
  have nA := ac.ne _ hA
  have dB := (lc.ln _ hB).comp x m2
  have nB := lc.ln_ne _ hB
  have k3 := k1.1
  have k4 := k1.2
  have m3 := m1.1
  have m4 := m1.2
  refine ⟨by tauto, by tauto, by ring, _, dA.mul dB, ?_⟩
  try simp only [Function.comp_apply]
  ring

/-- The conditions of `rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction` are exact: if `rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts` holds, so do the conditions. -/
theorem rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (lc : LogDerivativeLaws I) (ac : ArctanDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.conditions rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.body rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.result rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome₁ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctan (.fn "v" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn
        "w" (.args [(.var "x")]))))))]))
    (hsome₂ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan
        (.fn "v" (.args [(.var "x")]))))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctan (.fn
        "v" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
        (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args [])) ∧
      ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w"
          (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
          (.app1 .arctan (.fn "v" (.args [(.var "x")]))))))]) (.args [])) := by
  have key : ∀ t : 𝕜, (∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] ∧ I.ext.fnDefined "v" [v] ∧
      I.arctanDefined (I.ext.fn "v" [v]) ∧
      I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v])) →
      DifferentiableAt 𝕜 (fun v => I.ext.fn "v" [v]) t ∧
        DifferentiableAt 𝕜 (fun v => I.ext.fn "w" [v]) t := by
    intro t hN
    obtain ⟨Φ, h1⟩ := exists_later_integrands_defined_of_three_shared H (by decide) env hc t
      (hN.mono fun v hv => by
        simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
            DefinedWithPowers,
          K.pow_neg_one] at hv ⊢
        tauto)
    have h1 := h1.self_of_nhds
    simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
      DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, rd.dom] at h1
    tauto
  refine ⟨(conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents K rfl).2 ⟨trivial, hsome₁, (dd _).2 fun t hN => ?_⟩,
    (conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents K rfl).2 ⟨trivial, hsome₂, (dd _).2 fun t hN => ?_⟩⟩
  all_goals
    simp [-eventually_and, eval, evalArguments, Defined, DefinedArguments] at hN ⊢
    obtain ⟨hv1, hw1⟩ := key t (hN.mono fun v hv => by tauto)
    have hv := hN.self_of_nhds
  · have hf : I.arctanDefined (I.ext.fn "v" [t]) := by tauto
    exact (ac.arctan _ hf).differentiableAt.comp t hv1
  · have hf : I.lnDefined (I.ext.fn "w" [t]) := by tauto
    exact (lc.ln _ hf).differentiableAt.comp t hw1

theorem rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads
    rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)
        (.arctan_real E) (.ln_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

/-- `rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts` where the two inner functions are differentiable. -/
def rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts with
  id := rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0)
      (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))])
      (.args []), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w"
      (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
      (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))))))]) (.args [])]}

noncomputable def rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) (ac : ArctanDerivativeLaws I) (ha :
    HasDifferentiableInverseOn I.arctan I.arctanDefined)
    (hb : HasDifferentiableInverseOn I.ln I.lnDefined) (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.conditions rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.body
        rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.result rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.three_shared_integral_reduction_holds (V := .app2 .mul (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int
      (-1)))) (.app1 .ln (.fn "w" (.args [(.var "x")])))) (c₂ := 1) (c₃ := -1) (by decide)
    (fun ρ => by simp [exprValue, TermIsDefined]) (fun ρ => by simp [exprValue, TermIsDefined]) fun env hc x hN y => ?_
  simp only [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction, rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow] at hc hN ⊢
  have e0 : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simp only [e0, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_one] at hc
  have hN1 : ∀ᶠ v in 𝓝 x, (I.ext.fnDefined "v" [v] ∧ I.ext.fn "v" [v] ≠ 0) ∧ I.arctanDefined
      (I.ext.fn "v" [v])⁻¹ :=
    hN.mono fun v hv => by tauto
  have hN2 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2, -⟩ := rd.hasDerivAt_unknown_of_differentiableAt_comp_inv ha hN1 (((dd _).1 hc.1.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  obtain ⟨m1, m2, -⟩ := rd.derivative_head_defined_and_eq_at_inner hb hN2 (((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hx := hN.self_of_nhds
  have hA : I.arctanDefined (I.ext.fn "v" [x])⁻¹ := by tauto
  have hB : I.lnDefined (I.ext.fn "w" [x]) := by tauto
  have h0 : I.ext.fn "v" [x] ≠ 0 := by tauto
  have nA : 1 + I.ext.fn "v" [x] ^ 2 ≠ 0 := by
    intro h
    refine ac.ne _ hA ?_
    field_simp
    linear_combination h
  have dA : HasDerivAt (fun v => I.arctan (I.ext.fn "v" [v])⁻¹)
      (-(1 + I.ext.fn "v" [x] ^ 2)⁻¹ * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v"
          [v]] [x]) x := by
    refine ((ac.arctan _ hA).comp x (k2.fun_inv h0)).congr_deriv ?_
    have h1 : I.ext.fn "v" [x] ^ 2 + 1 ≠ 0 := fun h => nA (by linear_combination h)
    rw [show 1 + (I.ext.fn "v" [x])⁻¹ ^ 2 =
      (I.ext.fn "v" [x] ^ 2 + 1) * (I.ext.fn "v" [x] ^ 2)⁻¹ by field_simp,
      show 1 + I.ext.fn "v" [x] ^ 2 = I.ext.fn "v" [x] ^ 2 + 1 by ring]
    field_simp
  have dB := (lc.ln _ hB).comp x m2
  have nB := lc.ln_ne _ hB
  have k3 := k1.1
  have k4 := k1.2
  have m3 := m1.1
  have m4 := m1.2
  refine ⟨by tauto, by tauto, by ring, _, dA.mul dB, ?_⟩
  try simp only [Function.comp_apply]
  ring

/-- The conditions of `rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction` are exact: if `rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts` holds, so do the conditions. -/
theorem rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (lc : LogDerivativeLaws I) (ac : ArctanDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.conditions rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.body rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.result rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome₁ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctan (.pow (.fn "v" (.args
        [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var
        "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]))
    (hsome₂ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan
        (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctan (.pow
        (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u"
        (.args [(.var "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args [])) ∧
      ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w"
          (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
          (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))))))]) (.args [])) := by
  have key : ∀ t : 𝕜, (∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] ∧ (I.ext.fnDefined "v" [v] ∧ I.ext.fn
      "v" [v] ≠ 0) ∧ I.arctanDefined (I.ext.fn "v" [v])⁻¹ ∧
      I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v])) →
      DifferentiableAt 𝕜 (fun v => I.ext.fn "v" [v]) t ∧
        DifferentiableAt 𝕜 (fun v => I.ext.fn "w" [v]) t := by
    intro t hN
    obtain ⟨Φ, h1⟩ := exists_later_integrands_defined_of_three_shared H (by decide) env hc t
      (hN.mono fun v hv => by
        simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
            DefinedWithPowers,
          K.pow_neg_one] at hv ⊢
        tauto)
    have h1 := h1.self_of_nhds
    simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
      DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, rd.dom] at h1
    tauto
  refine ⟨(conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents K rfl).2 ⟨trivial, hsome₁, (dd _).2 fun t hN => ?_⟩,
    (conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents K rfl).2 ⟨trivial, hsome₂, (dd _).2 fun t hN => ?_⟩⟩
  all_goals
    simp [-eventually_and, eval, evalArguments, Defined, DefinedArguments, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hN ⊢
    obtain ⟨hv1, hw1⟩ := key t (hN.mono fun v hv => by tauto)
    have hv := hN.self_of_nhds
  · have hf : I.arctanDefined (I.ext.fn "v" [t])⁻¹ := by tauto
    exact (ac.arctan _ hf).differentiableAt.comp t (hv1.fun_inv (by tauto))
  · have hf : I.lnDefined (I.ext.fn "w" [t]) := by tauto
    exact (lc.ln _ hf).differentiableAt.comp t hw1

theorem rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads
    rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)
        (.arctan_real E) (.ln_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

/-- `rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts` where the two inner functions are differentiable. -/
def rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts with
  id := rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctan (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u"
      (.args [(.var "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args []), .pred
      ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var
      "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan (.fn
      "v" (.args [(.var "x")]))))))]) (.args [])]}

noncomputable def rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) (ac : ArctanDerivativeLaws I) (ha
    : HasDifferentiableInverseOn I.arctan I.arctanDefined)
    (hb : HasDifferentiableInverseOn I.ln I.lnDefined) (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.conditions
        rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.body rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.result
        rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.three_shared_integral_reduction_holds (V := .app2 .mul (.app1 .arctan (.fn "v" (.args [(.var "x")]))) (.app1 .ln
      (.fn "w" (.args [(.var "x")])))) (c₂ := -1) (c₃ := -1) (by decide)
    (fun ρ => by simp [exprValue, TermIsDefined]) (fun ρ => by simp [exprValue, TermIsDefined]) fun env hc x hN y => ?_
  simp only [rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction, rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold,
      ConditionHolds,
      ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow] at hc hN ⊢
  have hN1 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "v" [v] ∧ I.arctanDefined (I.ext.fn "v" [v]) :=
    hN.mono fun v hv => by tauto
  have hN2 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2, -⟩ := rd.derivative_head_defined_and_eq_at_inner ha hN1 (((dd _).1 hc.1.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  obtain ⟨m1, m2, -⟩ := rd.derivative_head_defined_and_eq_at_inner hb hN2 (((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hx := hN.self_of_nhds
  have hA : I.arctanDefined (I.ext.fn "v" [x]) := by tauto
  have hB : I.lnDefined (I.ext.fn "w" [x]) := by tauto
  have dA := (ac.arctan _ hA).comp x k2
  have nA := ac.ne _ hA
  have dB := (lc.ln _ hB).comp x m2
  have nB := lc.ln_ne _ hB
  have k3 := k1.1
  have k4 := k1.2
  have m3 := m1.1
  have m4 := m1.2
  refine ⟨by tauto, by tauto, by ring, _, dA.mul dB, ?_⟩
  try simp only [Function.comp_apply]
  ring

/-- The conditions of `rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction` are exact: if `rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts` holds, so do the
    conditions. -/
theorem rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (lc : LogDerivativeLaws I) (ac : ArctanDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.conditions rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.body rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.result
        rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome₁ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctan (.fn "v" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn
        "w" (.args [(.var "x")]))))))]))
    (hsome₂ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan
        (.fn "v" (.args [(.var "x")]))))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctan (.fn
        "v" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
        (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args [])) ∧
      ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w"
          (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
          (.app1 .arctan (.fn "v" (.args [(.var "x")]))))))]) (.args [])) := by
  have key : ∀ t : 𝕜, (∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] ∧ I.ext.fnDefined "v" [v] ∧
      I.arctanDefined (I.ext.fn "v" [v]) ∧
      I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v])) →
      DifferentiableAt 𝕜 (fun v => I.ext.fn "v" [v]) t ∧
        DifferentiableAt 𝕜 (fun v => I.ext.fn "w" [v]) t := by
    intro t hN
    obtain ⟨Φ, h1⟩ := exists_later_integrands_defined_of_three_shared H (by decide) env hc t
      (hN.mono fun v hv => by
        simp [rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
            DefinedWithPowers,
          K.pow_neg_one] at hv ⊢
        tauto)
    have h1 := h1.self_of_nhds
    simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
      DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, rd.dom] at h1
    tauto
  refine ⟨(conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents K rfl).2 ⟨trivial, hsome₁, (dd _).2 fun t hN => ?_⟩,
    (conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents K rfl).2 ⟨trivial, hsome₂, (dd _).2 fun t hN => ?_⟩⟩
  all_goals
    simp [-eventually_and, eval, evalArguments, Defined, DefinedArguments] at hN ⊢
    obtain ⟨hv1, hw1⟩ := key t (hN.mono fun v hv => by tauto)
    have hv := hN.self_of_nhds
  · have hf : I.arctanDefined (I.ext.fn "v" [t]) := by tauto
    exact (ac.arctan _ hf).differentiableAt.comp t hv1
  · have hf : I.lnDefined (I.ext.fn "w" [t]) := by tauto
    exact (lc.ln _ hf).differentiableAt.comp t hw1

theorem rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)
        (.arctan_real E) (.ln_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

/-- `rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts` where the two inner functions are differentiable. -/
def rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts with
  id := rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0)
      (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))])
      (.args []), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w"
      (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
      (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))))))]) (.args [])]}

noncomputable def rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) (ac : ArctanDerivativeLaws I) (ha
    : HasDifferentiableInverseOn I.arctan I.arctanDefined)
    (hb : HasDifferentiableInverseOn I.ln I.lnDefined) (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.conditions
        rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.body rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.result
        rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.three_shared_integral_reduction_holds (V := .app2 .mul (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int
      (-1)))) (.app1 .ln (.fn "w" (.args [(.var "x")])))) (c₂ := 1) (c₃ := -1) (by decide)
    (fun ρ => by simp [exprValue, TermIsDefined]) (fun ρ => by simp [exprValue, TermIsDefined]) fun env hc x hN y => ?_
  simp only [rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction, rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold,
      ConditionHolds,
      ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow] at hc hN ⊢
  have e0 : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simp only [e0, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_one] at hc
  have hN1 : ∀ᶠ v in 𝓝 x, (I.ext.fnDefined "v" [v] ∧ I.ext.fn "v" [v] ≠ 0) ∧ I.arctanDefined
      (I.ext.fn "v" [v])⁻¹ :=
    hN.mono fun v hv => by tauto
  have hN2 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2, -⟩ := rd.hasDerivAt_unknown_of_differentiableAt_comp_inv ha hN1 (((dd _).1 hc.1.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  obtain ⟨m1, m2, -⟩ := rd.derivative_head_defined_and_eq_at_inner hb hN2 (((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hx := hN.self_of_nhds
  have hA : I.arctanDefined (I.ext.fn "v" [x])⁻¹ := by tauto
  have hB : I.lnDefined (I.ext.fn "w" [x]) := by tauto
  have h0 : I.ext.fn "v" [x] ≠ 0 := by tauto
  have nA : 1 + I.ext.fn "v" [x] ^ 2 ≠ 0 := by
    intro h
    refine ac.ne _ hA ?_
    field_simp
    linear_combination h
  have dA : HasDerivAt (fun v => I.arctan (I.ext.fn "v" [v])⁻¹)
      (-(1 + I.ext.fn "v" [x] ^ 2)⁻¹ * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v"
          [v]] [x]) x := by
    refine ((ac.arctan _ hA).comp x (k2.fun_inv h0)).congr_deriv ?_
    have h1 : I.ext.fn "v" [x] ^ 2 + 1 ≠ 0 := fun h => nA (by linear_combination h)
    rw [show 1 + (I.ext.fn "v" [x])⁻¹ ^ 2 =
      (I.ext.fn "v" [x] ^ 2 + 1) * (I.ext.fn "v" [x] ^ 2)⁻¹ by field_simp,
      show 1 + I.ext.fn "v" [x] ^ 2 = I.ext.fn "v" [x] ^ 2 + 1 by ring]
    field_simp
  have dB := (lc.ln _ hB).comp x m2
  have nB := lc.ln_ne _ hB
  have k3 := k1.1
  have k4 := k1.2
  have m3 := m1.1
  have m4 := m1.2
  refine ⟨by tauto, by tauto, by ring, _, dA.mul dB, ?_⟩
  try simp only [Function.comp_apply]
  ring

/-- The conditions of `rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction` are exact: if `rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts` holds, so do the
    conditions. -/
theorem rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (lc : LogDerivativeLaws I) (ac : ArctanDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.conditions rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.body rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.result
        rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome₁ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctan (.pow (.fn "v" (.args
        [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var
        "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]))
    (hsome₂ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan
        (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctan (.pow
        (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u"
        (.args [(.var "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args [])) ∧
      ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w"
          (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
          (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))))))]) (.args [])) := by
  have key : ∀ t : 𝕜, (∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] ∧ (I.ext.fnDefined "v" [v] ∧ I.ext.fn
      "v" [v] ≠ 0) ∧ I.arctanDefined (I.ext.fn "v" [v])⁻¹ ∧
      I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v])) →
      DifferentiableAt 𝕜 (fun v => I.ext.fn "v" [v]) t ∧
        DifferentiableAt 𝕜 (fun v => I.ext.fn "w" [v]) t := by
    intro t hN
    obtain ⟨Φ, h1⟩ := exists_later_integrands_defined_of_three_shared H (by decide) env hc t
      (hN.mono fun v hv => by
        simp [rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
            DefinedWithPowers,
          K.pow_neg_one] at hv ⊢
        tauto)
    have h1 := h1.self_of_nhds
    simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
      DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, rd.dom] at h1
    tauto
  refine ⟨(conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents K rfl).2 ⟨trivial, hsome₁, (dd _).2 fun t hN => ?_⟩,
    (conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents K rfl).2 ⟨trivial, hsome₂, (dd _).2 fun t hN => ?_⟩⟩
  all_goals
    simp [-eventually_and, eval, evalArguments, Defined, DefinedArguments, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hN ⊢
    obtain ⟨hv1, hw1⟩ := key t (hN.mono fun v hv => by tauto)
    have hv := hN.self_of_nhds
  · have hf : I.arctanDefined (I.ext.fn "v" [t])⁻¹ := by tauto
    exact (ac.arctan _ hf).differentiableAt.comp t (hv1.fun_inv (by tauto))
  · have hf : I.lnDefined (I.ext.fn "w" [t]) := by tauto
    exact (lc.ln _ hf).differentiableAt.comp t hw1

theorem rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)
        (.arctan_real E) (.ln_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

end

end OSR.Rubi
