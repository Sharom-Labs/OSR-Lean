module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_04_01.StatedRules001To019
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Sine quadratic expansions with arbitrary power of the affine factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The coefficient balance does not involve the order of the common sine power. -/
def rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder : CalculusRule := { rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansion with
  id := "integration.rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.1 (a+b sin)^m (A+B sin+C sin^2):8"
  conditions := [.eq (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.int (-1)) (.var "B"))) (.var "C")) (.int 0)] }

theorem rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder.conditions
      rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder.body rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder.result
      rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder, rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two] at *
  have he1 := hcs
  have hv1 : C = -(A + (-B)) := by linear_combination he1
  subst hv1
  clear he1
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  ring

theorem rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder_holds_real : rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder.HoldsForAllExponents .real :=
  rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder_holds_complex : rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder_instance_real :
    let r := rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "A" then (1 : ℝ) else if s = "B" then (2 : ℝ) else if s = "C" then (1 : ℝ) else if s = "a" then (1 : ℝ) else if s = "b" then (1 : ℝ) else if s = "f" then (1 : ℝ) else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder, rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, K.pow_two, FieldInterpretation.real, PowerExtension.real]

theorem rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder_instance_complex :
    let r := rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "A" then (1 : ℂ) else if s = "B" then (2 : ℂ) else if s = "C" then (1 : ℂ) else if s = "a" then (1 : ℂ) else if s = "b" then (1 : ℂ) else if s = "f" then (1 : ℂ) else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansionWithAnyOrder, rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, K.pow_two, FieldInterpretation.complex, PowerExtension.complex]

/-- The coefficient balance does not involve the order of the common sine power. -/
def rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder : CalculusRule := { rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansion with
  id := "integration.rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.1 (a+b sin)^m (A+B sin+C sin^2):9"
  conditions := [.eq (.app2 .add (.var "A") (.var "C")) (.int 0)] }

theorem rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder.conditions
      rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder.body rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder.result
      rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder, rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two] at *
  have he1 := hcs
  have hv1 : C = -A := by linear_combination he1
  subst hv1
  clear he1
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  ring

theorem rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder_holds_real : rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder.HoldsForAllExponents .real :=
  rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder_holds_complex : rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder_instance_real :
    let r := rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "A" then (1 : ℝ) else if s = "C" then (-1 : ℝ) else if s = "a" then (1 : ℝ) else if s = "b" then (1 : ℝ) else if s = "f" then (1 : ℝ) else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder, rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, K.pow_two, FieldInterpretation.real, PowerExtension.real]

theorem rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder_instance_complex :
    let r := rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "A" then (1 : ℂ) else if s = "C" then (-1 : ℂ) else if s = "a" then (1 : ℂ) else if s = "b" then (1 : ℂ) else if s = "f" then (1 : ℂ) else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansionWithAnyOrder, rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, K.pow_two, FieldInterpretation.complex, PowerExtension.complex]

end OSR.Rubi
