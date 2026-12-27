module

public import OSR.Calculus
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules001To022WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules004To026WithPowersOfLinear
public import OSR.SymbolicDerivative.Laws
import Mathlib.Data.String.Basic
import OSR.FractionalPower.Semantics
import OSR.SymbolicDerivative.OneIntegral
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerValues

@[expose] public section
noncomputable section

/-! # Section 1.2.1.2, about the statements of its rules: a quadratic that the conditions of rule 1 make constant, and the proofs of rule 13

Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem quadratic_power_eq_constant_of_constant_case (env : String → 𝕜)
    (hc : ∀ c ∈ Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase.conditions, c.Holds I env) (t : 𝕜) :
    (Defined I (Function.update env "x" t) powerPOfQuadraticABC → Defined I env aPowerP) ∧
    eval I (Function.update env "x" t) powerPOfQuadraticABC = eval I env aPowerP := by
  have h := hc Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase.conditions[0]! (by simp [Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase])
  have hz := hc (.eq (.var "c") (.int 0)) (by simp [Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase])
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [Condition.Holds, Defined, eval] at hz
  norm_num [Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase, Condition.Holds, Defined, eval, two, hz] at h
  norm_num [powerPOfQuadraticABC, aPowerP, linearExpression, Defined, eval, two, hz, h]

end

end OSR.Toolkit

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

set_option maxHeartbeats 600000 in
theorem rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionExponentOneCase_holds_of_laws_integer_exponents [CharZero 𝕜] (C : DerivativeLaws I) (cs : List Condition) (hc : Condition.eq (.var "p") (.int 1) ∈ cs) :
    AntiderivativeHoldsUnderConditions I "x" cs rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionExponentOneCase.body Toolkit.antiderivativeOfReciprocalCubicBinomialPower := by
  refine antiderivative_holds_of_symbolic_derivative_on_open C _ _ ?_
  intro env hcs t _
  have ep := hcs _ hc
  norm_num [Condition.Holds, Defined, eval] at ep
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  have one : I.toInt? (1 : 𝕜) = some 1 := (I.toInt?_eq _ _).mpr (by simp)
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionExponentOneCase, Toolkit.antiderivativeOfReciprocalCubicBinomialPower, Toolkit.powerPOfQuadraticABC, Toolkit.linearExpression, IsDifferentiable, derivativeExpr, Defined, eval, Expr.varList, ep, one, two]
  ring

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

set_option maxHeartbeats 900000 in
theorem rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient_holds_of_laws_integer_exponents (C : DerivativeLaws I) (cs : List Condition)
    (hc : Condition.ne (.var "p") (.int (-1)) ∈ cs) (hd : Condition.ne Toolkit.fourACMinusBSquared (.int 0) ∈ cs) :
    ReductionHolds I "x" cs rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient.body rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient.result rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient.integrals := by
  refine reductionHolds_of_derivative_add_mul_pointwise C _ Toolkit.quadraticPowerRaisingBoundaryTerm Toolkit.powerPPlusOneOfQuadraticABC Toolkit.quadraticPowerRaisingCoefficient (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hg := hcs _ hd
  have hne := hcs _ hc
  norm_num [Toolkit.fourACMinusBSquared, Condition.Holds, Defined, eval] at hg hne
  have h1 : env "p" + 1 ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_left h)
  have h0 := hF.self_of_nhds
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient, Toolkit.powerPOfQuadraticABC, Defined, eval, hp] at h0
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  have one : I.toInt? (1 : 𝕜) = some 1 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient, Toolkit.powerPOfQuadraticABC, Toolkit.linearExpression, Defined, eval, hp, two] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient, Toolkit.powerPOfQuadraticABC, Toolkit.linearExpression, Toolkit.quadraticPowerRaisingBoundaryTerm, Toolkit.quadraticPowerRaisingCoefficient, Toolkit.reciprocalOfPPlusOneTimesFourACMinusBSquared, Toolkit.twoAEMinusBD, Toolkit.bEMinusTwoCD,
    Toolkit.fourACMinusBSquared, Toolkit.powerPPlusOneOfQuadraticABC, Toolkit.exponentPlusOne, Defined, IsDifferentiable, derivativeExpr, eval, Expr.varList, hp, Toolkit.toInt_add_one hp, Toolkit.toInt_neg_one, two, one, h1, hg]
  all_goals try solve | grind -ring
  rw [Toolkit.zpow_succ_of_ne_zero _ p h0]
  generalize (env "a" + env "b" * t + env "c" * t^2)^p = P
  rw [mul_right_comm _ (_⁻¹ * _⁻¹), ← add_mul, ← mul_inv_rev, ← div_eq_mul_inv,
    eq_div_iff (mul_ne_zero h1 hg)]
  ring

end

end OSR.Rubi
