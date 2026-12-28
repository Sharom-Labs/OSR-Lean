module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.LinearCombination

public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules005To027AndUnreleasedRules021To027
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals
import OSR.Toolkit.LawsWithHeads

@[expose] public noncomputable section

/-! # Arcsinh by parts, independent of the order of the quadratic factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions : CalculusRule :=
  { rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts with
    id := "integration.rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n.m:12"
    conditions := [] }

def rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads

theorem rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.conditions rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.body rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.result rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions, rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩


def rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions : CalculusRule :=
  { rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts with
    id := "integration.rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:25"
    conditions := [] }

def rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads

theorem rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.conditions rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.body rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.result
        rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions, rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩


/-- The noninteger orders `m=p=1/2` are valid on positive affine and quadratic bases. -/
def quadraticWeightSample {K : Type} [Field K] (s : String) : K :=
  if s = "m" ∨ s = "p" then 1/2 else 1

theorem rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_instance_real :
    let R := rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions
    let env : String → ℝ := quadraticWeightSample
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 0) R.body := by
  norm_num [rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions, rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts, quadraticWeightSample, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real]

theorem rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_instance_complex :
    let R := rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions
    let env : String → ℂ := quadraticWeightSample
    (∀ c ∈ R.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
      HasValueOffCuts .complex .complex .complex R.varyingVariables
        (Function.update env "x" 0) (undefinedOnBranchCutsOf R.body R.offCutComplex) := by
  norm_num [rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions, rubi07_01_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts, quadraticWeightSample, HasValueOffCuts,
    undefinedOnBranchCutsOf, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList]

theorem rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_instance_real :
    let R := rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions
    let env : String → ℝ := quadraticWeightSample
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 0) R.body := by
  norm_num [rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions, rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts, quadraticWeightSample, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real]

theorem rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_instance_complex :
    let R := rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions
    let env : String → ℂ := quadraticWeightSample
    (∀ c ∈ R.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
      HasValueOffCuts .complex .complex .complex R.varyingVariables
        (Function.update env "x" 0) (undefinedOnBranchCutsOf R.body R.offCutComplex) := by
  norm_num [rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions, rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts, quadraticWeightSample, HasValueOffCuts,
    undefinedOnBranchCutsOf, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList]

end OSR.Rubi
