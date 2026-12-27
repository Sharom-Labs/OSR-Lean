module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules005To029AndUnreleasedRules023To029
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: real forms of the rules by parts for a general function

The printed results have `√(1 - c² x²)`, which has no real value where `arccosh(c x)` has one. With
`1/(√(-1 + c x) √(1 + c x))` in the integral that remains, the coefficient is the constant `-b c`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi07_02_05Rule005PolynomialTimesLinearInArccoshByPartsRealForm : CalculusRule := {rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts with
  id := rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts.id ++ "RealForm"
  conditions := []
  result := .app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1"))
    (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.fn "Px" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]}

def rubi07_02_05Rule005PolynomialTimesLinearInArccoshByPartsRealForm.heads : List HeadSemantics := []

theorem rubi07_02_05Rule005PolynomialTimesLinearInArccoshByPartsRealForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" [] rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts.body rubi07_02_05Rule005PolynomialTimesLinearInArccoshByPartsRealForm.result rubi07_02_05Rule005PolynomialTimesLinearInArccoshByPartsRealForm.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts with result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))), integrals := [("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF hN y z hz => ?_
  simp only [rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1

theorem rubi07_02_05Rule005PolynomialTimesLinearInArccoshByPartsRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule005PolynomialTimesLinearInArccoshByPartsRealForm.heads rubi07_02_05Rule005PolynomialTimesLinearInArccoshByPartsRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule005PolynomialTimesLinearInArccoshByPartsRealForm.heads], fun E _ => rubi07_02_05Rule005PolynomialTimesLinearInArccoshByPartsRealForm_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
    (ArccoshDerivativeLaws.real_with_heads E)⟩

def rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm : CalculusRule := {rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts with
  id := rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts.id ++ "RealForm"
  conditions := []
  result := .app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1"))
    (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]}

def rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm.heads : List HeadSemantics := []

theorem rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" [] rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts.body rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm.result rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts with result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))), integrals := [("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF hN y z hz => ?_
  simp only [rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1

theorem rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm.heads rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm.heads], fun E _ => rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
    (ArccoshDerivativeLaws.real_with_heads E)⟩

def rubi07_02_05Rule027FunctionTimesLinearInArccoshByPartsRealForm : CalculusRule := {rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts with
  id := rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts.id ++ "RealForm"
  conditions := []
  result := .app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1"))
    (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.fn "u" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]}

def rubi07_02_05Rule027FunctionTimesLinearInArccoshByPartsRealForm.heads : List HeadSemantics := []

theorem rubi07_02_05Rule027FunctionTimesLinearInArccoshByPartsRealForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" [] rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts.body rubi07_02_05Rule027FunctionTimesLinearInArccoshByPartsRealForm.result rubi07_02_05Rule027FunctionTimesLinearInArccoshByPartsRealForm.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts with result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))), integrals := [("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF hN y z hz => ?_
  simp only [rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1

theorem rubi07_02_05Rule027FunctionTimesLinearInArccoshByPartsRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule027FunctionTimesLinearInArccoshByPartsRealForm.heads rubi07_02_05Rule027FunctionTimesLinearInArccoshByPartsRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule027FunctionTimesLinearInArccoshByPartsRealForm.heads], fun E _ => rubi07_02_05Rule027FunctionTimesLinearInArccoshByPartsRealForm_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
    (ArccoshDerivativeLaws.real_with_heads E)⟩

def rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByPartsRealForm : CalculusRule := {rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts with
  id := rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts.id ++ "RealForm"
  conditions := []
  result := .app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1"))
    (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.fn "Px" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]}

def rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByPartsRealForm.heads : List HeadSemantics := []

theorem rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByPartsRealForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" [] rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts.body rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByPartsRealForm.result rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByPartsRealForm.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts with result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))), integrals := [("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF hN y z hz => ?_
  simp only [rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1

theorem rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByPartsRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByPartsRealForm.heads rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByPartsRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByPartsRealForm.heads], fun E _ => rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByPartsRealForm_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
    (ArccoshDerivativeLaws.real_with_heads E)⟩

def rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm : CalculusRule := {rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts with
  id := rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts.id ++ "RealForm"
  conditions := []
  result := .app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1"))
    (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]}

def rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm.heads : List HeadSemantics := []

theorem rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" [] rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts.body rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm.result rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts with result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))), integrals := [("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF hN y z hz => ?_
  simp only [rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1

theorem rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm.heads rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm.heads], fun E _ => rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByPartsRealForm_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
    (ArccoshDerivativeLaws.real_with_heads E)⟩

def rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByPartsRealForm : CalculusRule := {rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts with
  id := rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts.id ++ "RealForm"
  conditions := []
  result := .app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1"))
    (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.fn "u" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]}

def rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByPartsRealForm.heads : List HeadSemantics := []

theorem rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByPartsRealForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" [] rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts.body rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByPartsRealForm.result rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByPartsRealForm.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts with result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))), integrals := [("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF hN y z hz => ?_
  simp only [rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1

theorem rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByPartsRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByPartsRealForm.heads rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByPartsRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByPartsRealForm.heads], fun E _ => rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByPartsRealForm_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
    (ArccoshDerivativeLaws.real_with_heads E)⟩

end

end OSR.Rubi
