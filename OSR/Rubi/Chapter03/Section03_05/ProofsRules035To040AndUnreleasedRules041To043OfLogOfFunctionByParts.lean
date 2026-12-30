module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules001To043AndUnreleasedRule042
public import OSR.Rubi.Chapter03.Section03_05.StatedRules020To040AndUnreleasedRules041To043
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReductionDerivative
import OSR.FractionalPower.LiteralPowers
import OSR.Rubi.Chapter03.Section03_05.ProofsSharedLogarithmsAsWritten
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SharedIntegrals
import OSR.Toolkit.ThreeIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: proofs by parts with an arbitrary inner function (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi03_05Rule035LogOfFunctionOverQuadraticByParts` where the inner function is differentiable. -/
def rubi03_05Rule035LogOfFunctionOverQuadraticByPartsDifferentiableFunction : CalculusRule := {rubi03_05Rule035LogOfFunctionOverQuadraticByParts with
  id := rubi03_05Rule035LogOfFunctionOverQuadraticByParts.id ++ "DifferentiableFunction"
  conditions := rubi03_05Rule035LogOfFunctionOverQuadraticByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.int 1) (.pow
      (.app2 .add (.app2 .add (.var "Qx0") (.app2 .mul (.var "Qx1") (.var "x"))) (.app2 .mul (.var
      "Qx2") (.pow (.var "x") (.int 2)))) (.int (-1))))))]) (.args [])]}

noncomputable def rubi03_05Rule035LogOfFunctionOverQuadraticByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi03_05Rule035LogOfFunctionOverQuadraticByPartsDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I)
    (hi : HasDifferentiableInverseOn I.ln I.lnDefined)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_05Rule035LogOfFunctionOverQuadraticByPartsDifferentiableFunction.conditions rubi03_05Rule035LogOfFunctionOverQuadraticByPartsDifferentiableFunction.body
        rubi03_05Rule035LogOfFunctionOverQuadraticByPartsDifferentiableFunction.result rubi03_05Rule035LogOfFunctionOverQuadraticByPartsDifferentiableFunction.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.fn "u" (.args [(.var "x")]))))
    (V' := derivative% {rubi03_05Rule035LogOfFunctionOverQuadraticByParts with
      result := (.app1 .ln (.fn "u" (.args [(.var "x")])))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.var "I2")))
    (T' := derivative% {rubi03_05Rule035LogOfFunctionOverQuadraticByParts with
      result := (.app2 .mul (.int (-1)) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inr rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rubi03_05Rule035LogOfFunctionOverQuadraticByPartsDifferentiableFunction, rubi03_05Rule035LogOfFunctionOverQuadraticByParts, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ I.lnDefined (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' ((((dd _).1 hc.2.2.2 x (hN.mono fun v hv => by
    have e2 : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq (2 : 𝕜) 2).2 (by simp)
    have e1 : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)
    have p2 : ∀ u : 𝕜, P.pow u 2 = u ^ 2 := L.pow.pow_two
    simp [e1, e2]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : I.lnDefined (I.ext.fn "u" [x]) := by tauto
  have h0 := lc.ln_ne _ hf
  obtain ⟨s, o⟩ := FunctionHasDerivativeAt.ln lc hf rfl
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

/-- The condition of `rubi03_05Rule035LogOfFunctionOverQuadraticByPartsDifferentiableFunction` is exact: if `rubi03_05Rule035LogOfFunctionOverQuadraticByParts` holds, so does the condition. -/
theorem rubi03_05Rule035LogOfFunctionOverQuadraticByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (lc : LogDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_05Rule035LogOfFunctionOverQuadraticByParts.conditions rubi03_05Rule035LogOfFunctionOverQuadraticByParts.body rubi03_05Rule035LogOfFunctionOverQuadraticByParts.result rubi03_05Rule035LogOfFunctionOverQuadraticByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi03_05Rule035LogOfFunctionOverQuadraticByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var
        "Qx0") (.app2 .mul (.var "Qx1") (.var "x"))) (.app2 .mul (.var "Qx2") (.pow (.var "x")
        (.int 2)))) (.int (-1))))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "u"
        (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.int 1) (.pow (.app2 .add (.app2
        .add (.var "Qx0") (.app2 .mul (.var "Qx1") (.var "x"))) (.app2 .mul (.var "Qx2") (.pow
        (.var "x") (.int 2)))) (.int (-1))))))]) (.args [])) := by
  refine (conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents K rfl).2 ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := exists_second_integrand_defined_of_shared_reduction H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rubi03_05Rule035LogOfFunctionOverQuadraticByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
        K.pow_neg_one, K.pow_two, (I.toInt?_eq (2 : 𝕜) 2).2 (by simp),
        (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, rd.dom, (I.toInt?_eq (2 : 𝕜) 2).2 (by simp),
    (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : I.lnDefined (I.ext.fn "u" [t]) := by tauto
  exact (lc.ln _ hf).differentiableAt.comp t hu

theorem rubi03_05Rule035LogOfFunctionOverQuadraticByPartsDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule035LogOfFunctionOverQuadraticByPartsDifferentiableFunction.heads
    rubi03_05Rule035LogOfFunctionOverQuadraticByPartsDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule035LogOfFunctionOverQuadraticByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rubi03_05Rule035LogOfFunctionOverQuadraticByPartsDifferentiableFunction_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)  (.ln_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule035LogOfFunctionOverQuadraticByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi03_05Rule035LogOfFunctionOverQuadraticByPartsDifferentiableFunction.heads]) hE)⟩

/-- `rubi03_05Rule037FunctionTimesLogOfFunctionByParts` where the inner function is differentiable. -/
def rubi03_05Rule037FunctionTimesLogOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi03_05Rule037FunctionTimesLogOfFunctionByParts with
  id := rubi03_05Rule037FunctionTimesLogOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi03_05Rule037FunctionTimesLogOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def rubi03_05Rule037FunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi03_05Rule037FunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I)
    (hi : HasDifferentiableInverseOn I.ln I.lnDefined)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_05Rule037FunctionTimesLogOfFunctionByPartsDifferentiableFunction.conditions rubi03_05Rule037FunctionTimesLogOfFunctionByPartsDifferentiableFunction.body
        rubi03_05Rule037FunctionTimesLogOfFunctionByPartsDifferentiableFunction.result rubi03_05Rule037FunctionTimesLogOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.fn "u" (.args [(.var "x")]))))
    (V' := derivative% {rubi03_05Rule037FunctionTimesLogOfFunctionByParts with
      result := (.app1 .ln (.fn "u" (.args [(.var "x")])))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.var "I2")))
    (T' := derivative% {rubi03_05Rule037FunctionTimesLogOfFunctionByParts with
      result := (.app2 .mul (.int (-1)) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rubi03_05Rule037FunctionTimesLogOfFunctionByPartsDifferentiableFunction, rubi03_05Rule037FunctionTimesLogOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ I.lnDefined (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' ((((dd _).1 hc.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : I.lnDefined (I.ext.fn "u" [x]) := by tauto
  have h0 := lc.ln_ne _ hf
  obtain ⟨s, o⟩ := FunctionHasDerivativeAt.ln lc hf rfl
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

/-- The condition of `rubi03_05Rule037FunctionTimesLogOfFunctionByPartsDifferentiableFunction` is exact: if `rubi03_05Rule037FunctionTimesLogOfFunctionByParts` holds, so does the condition. -/
theorem rubi03_05Rule037FunctionTimesLogOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (lc : LogDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_05Rule037FunctionTimesLogOfFunctionByParts.conditions rubi03_05Rule037FunctionTimesLogOfFunctionByParts.body rubi03_05Rule037FunctionTimesLogOfFunctionByParts.result rubi03_05Rule037FunctionTimesLogOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi03_05Rule037FunctionTimesLogOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "u"
        (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args []))
        := by
  refine (conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents K rfl).2 ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := exists_second_integrand_defined_of_shared_reduction H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rubi03_05Rule037FunctionTimesLogOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers, DefinedWithPowers,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : I.lnDefined (I.ext.fn "u" [t]) := by tauto
  exact (lc.ln _ hf).differentiableAt.comp t hu

theorem rubi03_05Rule037FunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule037FunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads
    rubi03_05Rule037FunctionTimesLogOfFunctionByPartsDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule037FunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rubi03_05Rule037FunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)  (.ln_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule037FunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi03_05Rule037FunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

/-- `rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts` where the inner function is differentiable. -/
def rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts with
  id := rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I)
    (hi : HasDifferentiableInverseOn I.ln I.lnDefined)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsDifferentiableFunction.conditions
        rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsDifferentiableFunction.body rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsDifferentiableFunction.result
        rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.fn "u" (.args [(.var "x")]))))
    (V' := derivative% {rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts with
      result := (.app1 .ln (.fn "u" (.args [(.var "x")])))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.var "I2")))
    (T' := derivative% {rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts with
      result := (.app2 .mul (.int (-1)) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsDifferentiableFunction, rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold,
      ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ I.lnDefined (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' ((((dd _).1 hc.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : I.lnDefined (I.ext.fn "u" [x]) := by tauto
  have h0 := lc.ln_ne _ hf
  obtain ⟨s, o⟩ := FunctionHasDerivativeAt.ln lc hf rfl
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

/-- The condition of `rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsDifferentiableFunction` is exact: if `rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts` holds, so does the
    condition. -/
theorem rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (lc : LogDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts.conditions rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts.body rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts.result
        rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "u"
        (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args []))
        := by
  refine (conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents K rfl).2 ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := exists_second_integrand_defined_of_shared_reduction H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
          DefinedWithPowers,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedArgumentsWithPowers, DefinedWithPowers, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : I.lnDefined (I.ext.fn "u" [t]) := by tauto
  exact (lc.ln _ hf).differentiableAt.comp t hu

theorem rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)  (.ln_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

theorem rubi03_05Rule038FunctionTimesLogOfFunctionByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_05Rule038FunctionTimesLogOfFunctionByParts.conditions rubi03_05Rule038FunctionTimesLogOfFunctionByParts.body rubi03_05Rule038FunctionTimesLogOfFunctionByParts.result rubi03_05Rule038FunctionTimesLogOfFunctionByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.fn "u" (.args [(.var "x")]))))
    (V' := derivative% {rubi03_05Rule038FunctionTimesLogOfFunctionByParts with
      result := (.app1 .ln (.fn "u" (.args [(.var "x")])))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.var "I2")))
    (T' := derivative% {rubi03_05Rule038FunctionTimesLogOfFunctionByParts with
      result := (.app2 .mul (.int (-1)) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rubi03_05Rule038FunctionTimesLogOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue,
      Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow] at hc hF hN hz ⊢
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at (hN.mono fun v hv => by tauto) ((dd _).1 hc.2 x
    (hN.mono fun v hv => by tauto))
  have k7 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] := hN.mono fun v hv => by tauto
  have hf : I.lnDefined (I.ext.fn "u" [x]) := by tauto
  have h0 := lc.ln_ne _ hf
  obtain ⟨s, o⟩ := FunctionHasDerivativeAt.ln lc hf rfl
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

theorem rubi03_05Rule038FunctionTimesLogOfFunctionByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule038FunctionTimesLogOfFunctionByParts.heads rubi03_05Rule038FunctionTimesLogOfFunctionByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule038FunctionTimesLogOfFunctionByParts.heads, Heads.derivative, Heads.differentiable], fun E hE =>
    rubi03_05Rule038FunctionTimesLogOfFunctionByParts_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)  
      (derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule038FunctionTimesLogOfFunctionByParts.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi03_05Rule038FunctionTimesLogOfFunctionByParts.heads]) hE)⟩

theorem rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts.conditions rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts.body rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts.result
        rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.fn "u" (.args [(.var "x")]))))
    (V' := derivative% {rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts with
      result := (.app1 .ln (.fn "u" (.args [(.var "x")])))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.var "I2")))
    (T' := derivative% {rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts with
      result := (.app2 .mul (.int (-1)) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue,
      Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow] at hc hF hN hz ⊢
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at (hN.mono fun v hv => by tauto) ((dd _).1 hc.2 x
    (hN.mono fun v hv => by tauto))
  have k7 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] := hN.mono fun v hv => by tauto
  have hf : I.lnDefined (I.ext.fn "u" [x]) := by tauto
  have h0 := lc.ln_ne _ hf
  obtain ⟨s, o⟩ := FunctionHasDerivativeAt.ln lc hf rfl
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

theorem rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts.heads rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts.heads, Heads.derivative, Heads.differentiable], fun E hE =>
    rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)  
      (derivativeHeadHasItsMeaning_real (by simp [rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts.heads]) hE)⟩

/-- `rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts` where the two inner functions are differentiable. -/
def rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts with
  id := rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args
      [(.var "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args []), .pred ⟨"osr1",
      "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var "x")]))) (.app2
      .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn "v" (.args [(.var
      "x")]))))))]) (.args [])]}

noncomputable def rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) (ha : HasDifferentiableInverseOn I.ln
    I.lnDefined)
    (hb : HasDifferentiableInverseOn I.ln I.lnDefined) (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction.conditions rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction.body
        rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction.result rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.three_shared_integral_reduction_holds (V := .app2 .mul (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app1 .ln
      (.fn "w" (.args [(.var "x")])))) (c₂ := -1) (c₃ := -1) (by decide)
    (fun ρ => by simp [exprValue, TermIsDefined]) (fun ρ => by simp [exprValue, TermIsDefined]) fun env hc x hN y => ?_
  simp only [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction, rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow] at hc hN ⊢
  have hN1 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "v" [v] ∧ I.lnDefined (I.ext.fn "v" [v]) :=
    hN.mono fun v hv => by tauto
  have hN2 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2, -⟩ := rd.derivative_head_defined_and_eq_at_inner ha hN1 (((dd _).1 hc.1.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  obtain ⟨m1, m2, -⟩ := rd.derivative_head_defined_and_eq_at_inner hb hN2 (((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hx := hN.self_of_nhds
  have hA : I.lnDefined (I.ext.fn "v" [x]) := by tauto
  have hB : I.lnDefined (I.ext.fn "w" [x]) := by tauto
  have dA := (lc.ln _ hA).comp x k2
  have nA := lc.ln_ne _ hA
  have dB := (lc.ln _ hB).comp x m2
  have nB := lc.ln_ne _ hB
  have k3 := k1.1
  have k4 := k1.2
  have m3 := m1.1
  have m4 := m1.2
  refine ⟨by tauto, by tauto, by ring, _, dA.mul dB, ?_⟩
  try simp only [Function.comp_apply]
  ring

/-- The conditions of `rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction` are exact: if `rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts` holds, so do the conditions. -/
theorem rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (lc : LogDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.conditions rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.body rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.result rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome₁ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "v" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn
        "w" (.args [(.var "x")]))))))]))
    (hsome₂ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn
        "v" (.args [(.var "x")]))))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "v"
        (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
        (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args [])) ∧
      ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w"
          (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
          (.app1 .ln (.fn "v" (.args [(.var "x")]))))))]) (.args [])) := by
  have key : ∀ t : 𝕜, (∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] ∧ I.ext.fnDefined "v" [v] ∧
      I.lnDefined (I.ext.fn "v" [v]) ∧
      I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v])) →
      DifferentiableAt 𝕜 (fun v => I.ext.fn "v" [v]) t ∧
        DifferentiableAt 𝕜 (fun v => I.ext.fn "w" [v]) t := by
    intro t hN
    obtain ⟨Φ, h1⟩ := exists_later_integrands_defined_of_three_shared H (by decide) env hc t
      (hN.mono fun v hv => by
        simp [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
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
  · have hf : I.lnDefined (I.ext.fn "v" [t]) := by tauto
    exact (lc.ln _ hf).differentiableAt.comp t hv1
  · have hf : I.lnDefined (I.ext.fn "w" [t]) := by tauto
    exact (lc.ln _ hf).differentiableAt.comp t hw1

theorem rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction.heads
    rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (.ln_real E) (.ln_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

/-- `rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts` where the two inner functions are differentiable. -/
def rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts with
  id := rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args
      [(.var "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args []), .pred ⟨"osr1",
      "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var "x")]))) (.app2
      .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn "v" (.args [(.var
      "x")]))))))]) (.args [])]}

noncomputable def rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) (ha : HasDifferentiableInverseOn I.ln
    I.lnDefined)
    (hb : HasDifferentiableInverseOn I.ln I.lnDefined) (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction.conditions
        rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction.body rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction.result
        rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction.integrals := by
  refine L.three_shared_integral_reduction_holds (V := .app2 .mul (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app1 .ln
      (.fn "w" (.args [(.var "x")])))) (c₂ := -1) (c₃ := -1) (by decide)
    (fun ρ => by simp [exprValue, TermIsDefined]) (fun ρ => by simp [exprValue, TermIsDefined]) fun env hc x hN y => ?_
  simp only [rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction, rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts, List.cons_append, List.nil_append, AllConditionsHold,
      ConditionHolds,
      ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow] at hc hN ⊢
  have hN1 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "v" [v] ∧ I.lnDefined (I.ext.fn "v" [v]) :=
    hN.mono fun v hv => by tauto
  have hN2 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2, -⟩ := rd.derivative_head_defined_and_eq_at_inner ha hN1 (((dd _).1 hc.1.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  obtain ⟨m1, m2, -⟩ := rd.derivative_head_defined_and_eq_at_inner hb hN2 (((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hx := hN.self_of_nhds
  have hA : I.lnDefined (I.ext.fn "v" [x]) := by tauto
  have hB : I.lnDefined (I.ext.fn "w" [x]) := by tauto
  have dA := (lc.ln _ hA).comp x k2
  have nA := lc.ln_ne _ hA
  have dB := (lc.ln _ hB).comp x m2
  have nB := lc.ln_ne _ hB
  have k3 := k1.1
  have k4 := k1.2
  have m3 := m1.1
  have m4 := m1.2
  refine ⟨by tauto, by tauto, by ring, _, dA.mul dB, ?_⟩
  try simp only [Function.comp_apply]
  ring

/-- The conditions of `rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction` are exact: if `rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts` holds, so do the
    conditions. -/
theorem rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts_differentiable_condition_necessary (K : PowerDerivativeLaws I P) (lc : LogDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts.conditions rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts.body rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts.result
        rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts.conditions, ConditionHoldsWithPowers I P env c)
    (hsome₁ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "v" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn
        "w" (.args [(.var "x")]))))))]))
    (hsome₂ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn
        "v" (.args [(.var "x")]))))))])) :
    ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "v"
        (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
        (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args [])) ∧
      ConditionHoldsWithPowers I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w"
          (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
          (.app1 .ln (.fn "v" (.args [(.var "x")]))))))]) (.args [])) := by
  have key : ∀ t : 𝕜, (∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] ∧ I.ext.fnDefined "v" [v] ∧
      I.lnDefined (I.ext.fn "v" [v]) ∧
      I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v])) →
      DifferentiableAt 𝕜 (fun v => I.ext.fn "v" [v]) t ∧
        DifferentiableAt 𝕜 (fun v => I.ext.fn "w" [v]) t := by
    intro t hN
    obtain ⟨Φ, h1⟩ := exists_later_integrands_defined_of_three_shared H (by decide) env hc t
      (hN.mono fun v hv => by
        simp [rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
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
  · have hf : I.lnDefined (I.ext.fn "v" [t]) := by tauto
    exact (lc.ln _ hf).differentiableAt.comp t hv1
  · have hf : I.lnDefined (I.ext.fn "w" [t]) := by tauto
    exact (lc.ln _ hf).differentiableAt.comp t hw1

theorem rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction.heads rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (.ln_real E) (.ln_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

end

/-- With `u(z)=z` and `v(z)=0`, the written primitive jumps at `z=-1` even though both residuals have values. -/
theorem rubi03_05Rule038FunctionTimesLogOfFunctionByParts_not_holds_complex :
    ¬ rubi03_05Rule038FunctionTimesLogOfFunctionByParts.HoldsForAllExponentsWithHeads rubi03_05Rule038FunctionTimesLogOfFunctionByParts.heads .complex :=
  rubi03_05Rule038FunctionTimesLogOfFunctionByParts_cut_counterexample

/-- With `u(z)=z` and `v(z)=0`, the written primitive jumps at `z=-1` even though both residuals have values. -/
theorem rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts_not_holds_complex :
    ¬ rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts.HoldsForAllExponentsWithHeads rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts.heads .complex :=
  rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts_cut_counterexample

end OSR.Rubi
