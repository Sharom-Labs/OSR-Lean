module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules042To043AndUnreleasedRules042To043
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReductionDerivative
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: proofs by parts with an arbitrary inner function (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts` where the inner function is differentiable. -/
def rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts with
  id := rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arcsin (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (he : ∀ u,
    I.fnDefined .arcsin u → 1 - u ^ 2 ≠ 0)
    (hi : HasDifferentiableInverseOn (I.fn .arcsin) (I.fnDefined .arcsin))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction.conditions rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction.body
        rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction.result rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2"))))
    (T' := derivative% {rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction, rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ (I.fnDefined .arcsin) (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arcsin) (I.ext.fn "u" [x]) := by tauto
  have hr := ic.arcsin_root _ hf
  obtain ⟨s, o⟩ := FunctionHasDerivativeAt.arcsin ic hf (he _ hf) rfl
  have h0 := L.root_ne_zero hr (he _ hf)
  have e1 : 1 - I.ext.fn "u" [x] ^ 2 = 1 + -1 * I.ext.fn "u" [x] ^ 2 := by ring
  have e2 : 1 + -I.ext.fn "u" [x] ^ 2 = 1 + -1 * I.ext.fn "u" [x] ^ 2 := by ring
  rw [e1] at hr h0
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
    | (simp only [e2]; ring1)
    | (simp only [e2]; tauto)

/-- The condition of `rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction` is exact: if `rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts` holds, so does the condition. -/
theorem rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) (he : ∀ u,
    I.fnDefined .arcsin u → 1 - u ^ 2 ≠ 0)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.conditions rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.body rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.result rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arcsin (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arcsin (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := exists_second_integrand_defined_of_shared_reduction H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, DefinedSomewhereWithPowers, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arcsin) (I.ext.fn "u" [t]) := by tauto
  exact (ic.arcsin _ hf (he _ hf)).differentiableAt.comp t hu

theorem rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction.heads
    rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (fun _ h =>
        Complex.slitPlane_ne_zero h) (.arcsin_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

/-- `rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts` where the inner function is differentiable. -/
def rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts with
  id := rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arccos (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (he : ∀ u,
    I.fnDefined .arccos u → 1 - u ^ 2 ≠ 0)
    (hi : HasDifferentiableInverseOn (I.fn .arccos) (I.fnDefined .arccos))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction.conditions rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction.body
        rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction.result rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.var "b") (.var "I2")))
    (T' := derivative% {rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts with
      result := (.app2 .mul (.var "b") (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction, rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ (I.fnDefined .arccos) (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arccos) (I.ext.fn "u" [x]) := by tauto
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  obtain ⟨s, o⟩ := FunctionHasDerivativeAt.arccos ic hf (he _ hf) rfl
  have h0 := L.root_ne_zero hr (he _ hf)
  have e1 : 1 - I.ext.fn "u" [x] ^ 2 = 1 + -1 * I.ext.fn "u" [x] ^ 2 := by ring
  have e2 : 1 + -I.ext.fn "u" [x] ^ 2 = 1 + -1 * I.ext.fn "u" [x] ^ 2 := by ring
  rw [e1] at hr h0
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
    | (simp only [e2]; ring1)
    | (simp only [e2]; tauto)

/-- The condition of `rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction` is exact: if `rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts` holds, so does the condition. -/
theorem rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) (he : ∀ u,
    I.fnDefined .arccos u → 1 - u ^ 2 ≠ 0)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.conditions rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.body rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.result rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arccos (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arccos (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := exists_second_integrand_defined_of_shared_reduction H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, DefinedSomewhereWithPowers, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arccos) (I.ext.fn "u" [t]) := by tauto
  exact (ic.arccos _ ((ic.arccos_iff _).1 hf) (he _ hf)).differentiableAt.comp t hu

theorem rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction.heads
    rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (fun _ h =>
        Complex.slitPlane_ne_zero h) (.arccos_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

/-- `rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts` where the inner function is differentiable. -/
def rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts with
  id := rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arcsin (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (he : ∀ u,
    I.fnDefined .arcsin u → 1 - u ^ 2 ≠ 0)
    (hi : HasDifferentiableInverseOn (I.fn .arcsin) (I.fnDefined .arcsin))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction.conditions
        rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction.body rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction.result
        rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2")))
    (T' := derivative% {rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction, rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold,
      ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ (I.fnDefined .arcsin) (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arcsin) (I.ext.fn "u" [x]) := by tauto
  have hr := ic.arcsin_root _ hf
  obtain ⟨s, o⟩ := FunctionHasDerivativeAt.arcsin ic hf (he _ hf) rfl
  have h0 := L.root_ne_zero hr (he _ hf)
  have e1 : 1 - I.ext.fn "u" [x] ^ 2 = 1 + -1 * I.ext.fn "u" [x] ^ 2 := by ring
  have e2 : 1 + -I.ext.fn "u" [x] ^ 2 = 1 + -1 * I.ext.fn "u" [x] ^ 2 := by ring
  rw [e1] at hr h0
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
    | (simp only [e2]; ring1)
    | (simp only [e2]; tauto)

/-- The condition of `rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction` is exact: if `rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts` holds, so does the
    condition. -/
theorem rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) (he : ∀ u,
    I.fnDefined .arcsin u → 1 - u ^ 2 ≠ 0)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts.conditions rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts.body rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts.result
        rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arcsin (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arcsin (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := exists_second_integrand_defined_of_shared_reduction H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
          DefinedWithPowers,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, DefinedSomewhereWithPowers, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arcsin) (I.ext.fn "u" [t]) := by tauto
  exact (ic.arcsin _ hf (he _ hf)).differentiableAt.comp t hu

theorem rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction.heads rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (fun _ h =>
        Complex.slitPlane_ne_zero h) (.arcsin_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_complex (by simp [rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

/-- `rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts` where the inner function is differentiable. -/
def rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts with
  id := rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arccos (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (he : ∀ u,
    I.fnDefined .arccos u → 1 - u ^ 2 ≠ 0)
    (hi : HasDifferentiableInverseOn (I.fn .arccos) (I.fnDefined .arccos))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction.conditions
        rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction.body rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction.result
        rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.var "b") (.var "I2")))
    (T' := derivative% {rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts with
      result := (.app2 .mul (.var "b") (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction, rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold,
      ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ (I.fnDefined .arccos) (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arccos) (I.ext.fn "u" [x]) := by tauto
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  obtain ⟨s, o⟩ := FunctionHasDerivativeAt.arccos ic hf (he _ hf) rfl
  have h0 := L.root_ne_zero hr (he _ hf)
  have e1 : 1 - I.ext.fn "u" [x] ^ 2 = 1 + -1 * I.ext.fn "u" [x] ^ 2 := by ring
  have e2 : 1 + -I.ext.fn "u" [x] ^ 2 = 1 + -1 * I.ext.fn "u" [x] ^ 2 := by ring
  rw [e1] at hr h0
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
    | (simp only [e2]; ring1)
    | (simp only [e2]; tauto)

/-- The condition of `rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction` is exact: if `rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts` holds, so does the
    condition. -/
theorem rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) (he : ∀ u,
    I.fnDefined .arccos u → 1 - u ^ 2 ≠ 0)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts.conditions rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts.body rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts.result
        rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arccos (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arccos (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := exists_second_integrand_defined_of_shared_reduction H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
          DefinedWithPowers,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, DefinedSomewhereWithPowers, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arccos) (I.ext.fn "u" [t]) := by tauto
  exact (ic.arccos _ ((ic.arccos_iff _).1 hf) (he _ hf)).differentiableAt.comp t hu

theorem rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction.heads rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (fun _ h =>
        Complex.slitPlane_ne_zero h) (.arccos_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_complex (by simp [rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

end

end OSR.Rubi
