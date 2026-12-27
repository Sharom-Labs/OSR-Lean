module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules001To024AndUnreleasedRule027
public import OSR.Toolkit.LinearCombination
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
    conditions := []
    description := "Integration by parts for arbitrary coefficients and exponents" }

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
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "c" + (env "d" * x)) (env "m" + -1) = P.pow (env "c" + (env "d" * x)) (env
      "m") * (env "c" + (env "d" * x))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0]; field_simp <;> ring1)

theorem rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.heads rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.heads], fun E _ => rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients_holds_of_laws (.realWithHeads E) ⟩

/-- The unreleased spelling differs only in the grouping of the constant coefficient. -/
def rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients : CalculusRule :=
  { rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByParts with
    id := "integration.rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients"
    conditions := []
    result := rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByPartsAnyCoefficients.result
    description := "Integration by parts for arbitrary coefficients and exponents" }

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

end

end OSR.Rubi
