module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules024To026AndUnreleasedRule026
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReductionDerivative
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: proofs by parts with an arbitrary inner function (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts` where the inner function is differentiable. -/
def rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts with
  id := rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arccosh (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (hc' : ArccoshDerivativeLaws I) (he : ∀ u,
    I.fnDefined .arccosh u → -1 + u ≠ 0)
    (hi : HasDifferentiableInverseOn (I.fn .arccosh) (I.fnDefined .arccosh))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction.conditions rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction.body
        rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction.result rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2"))))
    (T' := derivative% {rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction, rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ (I.fnDefined .arccosh) (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arccosh) (I.ext.fn "u" [x]) := by tauto
  obtain ⟨hr1, hr2, hr3⟩ := hc'.root _ hf
  have h0 := mul_ne_zero (L.root_ne_zero hr1 (he _ hf)) (L.root_ne_zero hr2 hr3)
  obtain ⟨s, o⟩ := FunctionHasDerivativeAt.arccosh hc' hf (he _ hf) rfl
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

/-- The condition of `rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction` is exact: if `rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts` holds, so does the condition. -/
theorem rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (hc' : ArccoshDerivativeLaws I) (he : ∀ u,
    I.fnDefined .arccosh u → -1 + u ≠ 0)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.conditions rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.body rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.result rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arccosh (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arccosh (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := exists_second_integrand_defined_of_shared_reduction H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, DefinedSomewhereWithPowers, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arccosh) (I.ext.fn "u" [t]) := by tauto
  exact (hc'.arccosh _ hf (he _ hf)).differentiableAt.comp t hu

theorem rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction.heads
    rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E) (fun u h => fun h0 =>
        Complex.slitPlane_ne_zero h (by linear_combination h0)) (.arccosh_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_complex (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

/-- `rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts` where the inner function is differentiable. -/
def rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts with
  id := rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arccosh (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (hc' : ArccoshDerivativeLaws I) (he : ∀
    u, I.fnDefined .arccosh u → -1 + u ≠ 0)
    (hi : HasDifferentiableInverseOn (I.fn .arccosh) (I.fnDefined .arccosh))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction.conditions
        rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction.body rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction.result
        rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2")))
    (T' := derivative% {rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction, rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold,
      ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ (I.fnDefined .arccosh) (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arccosh) (I.ext.fn "u" [x]) := by tauto
  obtain ⟨hr1, hr2, hr3⟩ := hc'.root _ hf
  have h0 := mul_ne_zero (L.root_ne_zero hr1 (he _ hf)) (L.root_ne_zero hr2 hr3)
  obtain ⟨s, o⟩ := FunctionHasDerivativeAt.arccosh hc' hf (he _ hf) rfl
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

/-- The condition of `rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction` is exact: if `rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts` holds, so does the
    condition. -/
theorem rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (hc' : ArccoshDerivativeLaws I) (he : ∀ u,
    I.fnDefined .arccosh u → -1 + u ≠ 0)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.conditions rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.body rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.result
        rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arccosh (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arccosh (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := exists_second_integrand_defined_of_shared_reduction H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
          DefinedWithPowers,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, DefinedSomewhereWithPowers, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arccosh) (I.ext.fn "u" [t]) := by tauto
  exact (hc'.arccosh _ hf (he _ hf)).differentiableAt.comp t hu

theorem rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction.heads rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E) (fun u h => fun
        h0 => Complex.slitPlane_ne_zero h (by linear_combination h0)) (.arccosh_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_complex (by simp [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

end

end OSR.Rubi
