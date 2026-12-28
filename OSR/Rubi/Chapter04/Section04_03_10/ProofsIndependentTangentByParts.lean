module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules001To024AndUnreleasedRule027
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SharedIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.10: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Integration by parts uses the derivative of the affine power, not the choice of tangent coefficients. -/
def rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients : CalculusRule :=
  { rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByParts with
    id := "integration.rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m:16"
    description := "Integration by parts for arbitrary coefficients and exponents"
    conditions := [] }

def rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.heads : List HeadSemantics := []

theorem rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.conditions rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.body rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.result rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.var "m")))
    (V' := derivative% {rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients with
      result := (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.var "I2"))))
    (T' := derivative% {rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients, rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one, mul_one,
    IsDifferentiableTerm] at hF hN hz ⊢
  have d0 : P.powDefined (env "c" + (env "d" * x)) (env "m") := by tauto
  have t0 := L.pow.shift_defined _ _ (-1) d0
  push_cast at t0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1

theorem rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.heads rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.heads], fun E _ => rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients_holds_of_laws (.realWithHeads E) ⟩

/-- The unreleased spelling differs only in the grouping of the constant coefficient. -/
def rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients : CalculusRule :=
  { rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByParts with
    id := "integration.rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients"
    result := rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.result
    description := "Integration by parts for arbitrary coefficients and exponents"
    legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:27"
    conditions := [] }

def rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.heads : List HeadSemantics := []

theorem rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients_holds_real :
    rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.HoldsForAllExponentsWithHeads rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.heads .real :=
  rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients_holds_real

private theorem by_parts_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" ∨ s = "x" then 0 else if s = "c" then 3 else 1
    DefinedWithPowers I P env rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.body ∧
      DefinedWithPowers I P env rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.body := by
  simp only [rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients, rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByParts, rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients, rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByParts]
  read_rule
  norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, RealPowerIsDefined]


theorem rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients_holds_complex :
    rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.HoldsForAllExponentsWithHeads rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by simp [rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.heads, AllHeadsHaveMeaning],
    fun E _ => rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients_holds_of_laws (.complexWithHeads E)⟩

theorem rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients_holds_complex :
    rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.HoldsForAllExponentsWithHeads rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.heads .complex :=
  rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients_holds_complex

theorem rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients_instance_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "e" ∨ s = "x" then 0 else 1
    DefinedWithPowers I P env rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.body := by
  norm_num [rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients, rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByParts, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    Complex.one_mem_slitPlane]

theorem rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients_instance_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "e" ∨ s = "x" then 0 else 1
    DefinedWithPowers I P env rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.body := by
  norm_num [rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients, rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByParts, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    Complex.one_mem_slitPlane]

end

end OSR.Rubi
