module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules005To027AndUnreleasedRules021To027
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

/-!
# Integration by parts without the selection tests

Rubi 4.17.3.0 7.1.5 #9, #10 and #23 and the unreleased rules #23, #24 and #26 test their parameters to decide when to use the formula.
The variants `WithoutSelectionConditions` drop these tests: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 7.1.5 #9, without its selection tests: no condition is left. -/
def rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByParts with
  id := rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.1.5 #9, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByParts.heads

theorem rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions.conditions rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions.body rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions.result rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var
        "n")) (.var "I2"))))
    (T' := derivative% {rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
          (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions, rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arcsinh (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arcsinh (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arcsinh (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn
      .arcsinh (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arcsinh ic l6 rfl
  have e6 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05Rule009TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- Rubi 4.17.3.0 7.1.5 #10, without its selection tests: no condition is left. -/
def rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions : CalculusRule := { rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts with
  id := rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.1.5 #10, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts.heads

theorem rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions.conditions rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions.body rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions.result rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var
        "n")) (.var "I2"))))
    (T' := derivative% {rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
          (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions, rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arcsinh (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arcsinh (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arcsinh (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn
      .arcsinh (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arcsinh ic l6 rfl
  have e6 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions.heads rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions.heads, rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts.heads], fun E _ => rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions.heads rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions.heads, rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts.heads], fun E _ => rubi07_01_05Rule010QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- Rubi 4.17.3.0 7.1.5 #23, without its selection tests: no condition is left. -/
def rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByParts with
  id := rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.1.5 #23, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByParts.heads

theorem rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions.conditions rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions.body rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions.result rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions, rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05Rule023TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.1.5 #23, without its selection tests: no condition is left. -/
def rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts with
  id := rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.1.5 #23, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts.heads

theorem rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions.conditions rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions.body rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions.result
        rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.var "n")) (.var "I2")))
    (T' := derivative% {rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "c")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions, rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arcsinh (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arcsinh (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arcsinh (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn
      .arcsinh (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arcsinh ic l6 rfl
  have e6 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.1.5 #24, without its selection tests: no condition is left. -/
def rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions : CalculusRule := { rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts with
  id := rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.1.5 #24, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts.heads

theorem rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions.conditions rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions.body rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions.result
        rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.var "n")) (.var "I2")))
    (T' := derivative% {rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "c")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions, rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arcsinh (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arcsinh (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arcsinh (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn
      .arcsinh (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arcsinh ic l6 rfl
  have e6 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions.heads rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions.heads, rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts.heads], fun E _ => rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions.heads rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions.heads, rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts.heads], fun E _ => rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.1.5 #26, without its selection tests: no condition is left. -/
def rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts with
  id := rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.1.5 #26, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts.heads

theorem rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions.conditions rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions.body rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions.result
        rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions, rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
