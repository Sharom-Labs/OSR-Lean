module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules005To029AndUnreleasedRules023To029
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SharedIntegrals

/-!
# Integration by parts without the selection tests

Rubi 4.17.3.0 7.2.5 #9, #10, #14 and #25 and the unreleased rules #25, #26, #27 and #28 test their parameters to decide when to use the formula.
The variants `WithoutSelectionConditions` drop these tests: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 7.2.5 #9, without its selection tests: no condition is left. -/
def rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions : CalculusRule := { rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts with
  id := rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.2.5 #9, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts.heads

theorem rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions.conditions rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions.body rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions.result rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var
        "n")) (.var "I2"))))
    (T' := derivative% {rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
          (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions, rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn
      .arccosh (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z6 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arccosh hc l6 z6 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0]; field_simp <;> ring1)

theorem rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts.heads], fun E _ => rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
      (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts.heads], fun E _ => rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

/-- Rubi 4.17.3.0 7.2.5 #10, without its selection tests: no condition is left. -/
def rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions : CalculusRule := { rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts with
  id := rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.2.5 #10, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.heads

theorem rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions.conditions rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions.body rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions.result rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var
        "n")) (.var "I2"))))
    (T' := derivative% {rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
          (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions, rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn
      .arccosh (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z6 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arccosh hc l6 z6 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0]; field_simp <;> ring1)

theorem rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions.heads rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions.heads, rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.heads], fun E _ => rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads
      E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions.heads rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions.heads, rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.heads], fun E _ => rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

/-- Rubi 4.17.3.0 7.2.5 #14, without its selection tests: no condition is left. -/
def rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions : CalculusRule := { rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts with
  id := rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.2.5 #14, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts.heads

theorem rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.conditions rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.body rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.result rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions, rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads
      E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

/-- Rubi 4.17.3.0 7.2.5 #25, without its selection tests: no condition is left. -/
def rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions : CalculusRule := { rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts with
  id := rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.2.5 #25, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts.heads

theorem rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.conditions rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.body rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.result rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions, rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads
      E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.2.5 #25, without its selection tests: no condition is left. -/
def rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions : CalculusRule := { rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts with
  id := rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.2.5 #25, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts.heads

theorem rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions.conditions rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions.body rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions.result
        rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.var "n")) (.var "I2")))
    (T' := derivative% {rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "c")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions, rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn
      .arccosh (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z6 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arccosh hc l6 z6 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0]; field_simp <;> ring1)

theorem rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts.heads], fun E _ => rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts.heads], fun E _ => rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.2.5 #26, without its selection tests: no condition is left. -/
def rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions : CalculusRule := { rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts with
  id := rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.2.5 #26, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.heads

theorem rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions.conditions rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions.body rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions.result
        rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.var "n")) (.var "I2")))
    (T' := derivative% {rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "c")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions, rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn
      .arccosh (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z6 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arccosh hc l6 z6 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0]; field_simp <;> ring1)

theorem rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions.heads rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions.heads, rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.heads], fun E _ => rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions.heads rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions.heads, rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.heads], fun E _ => rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.2.5 #27, without its selection tests: no condition is left. -/
def rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions : CalculusRule := { rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts with
  id := rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.2.5 #27, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts.heads

theorem rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.conditions rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.body rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.result
        rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions, rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.2.5 #28, without its selection tests: no condition is left. -/
def rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions : CalculusRule := { rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts with
  id := rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.2.5 #28, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts.heads

theorem rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.conditions rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.body rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.result
        rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions, rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
