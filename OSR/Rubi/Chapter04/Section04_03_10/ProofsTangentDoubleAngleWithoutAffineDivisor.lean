module

public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules005To028
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace TangentDoubleAngle

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def inv (x : Expr) := Expr.pow x (.int (-1))
def affine := add (.var "c") (mul (.var "d") (.var "x"))
def phase := mul (.int 2) (add (.var "e") (mul (.var "f") (.var "x")))

def expand (r : CalculusRule) (n : ℤ) : CalculusRule :=
  let w := inv (Expr.pow affine (.int n))
  let coef (p : String) := inv (mul (.int 2) (.var p))
  { r with
    id := r.id ++ "WithoutAffineDivisor"
    result := add (mul (coef "a") (add (.var "J1") (.var "J2"))) (mul (coef "b") (.var "J3"))
    integrals := [("J1", w), ("J2", mul w (.app1 .cos phase)), ("J3", mul w (.app1 .sin phase))] }

private theorem double_angle {I : FieldInterpretation ℂ} (L : TrigAndExpLaws I) {a b z : ℂ}
    (hab : a ^ 2 + b ^ 2 = 0) (ht : I.tanDefined z) (hv : a + b * I.tan z ≠ 0) :
    a ≠ 0 ∧ b ≠ 0 ∧ (2 * a)⁻¹ * (1 + I.cos (2 * z)) + (2 * b)⁻¹ * I.sin (2 * z) = (a + b * I.tan z)⁻¹ := by
  have ha : a ≠ 0 := fun h => hv (by
    have hb : b = 0 := by simpa [h] using hab
    simp [h, hb])
  have hb : b ≠ 0 := fun h => ha (by simpa [h] using hab)
  refine ⟨ha, hb, ?_⟩
  have hC := L.tan_ne _ ht
  obtain ⟨hc, hs⟩ := L.double (2*z) z rfl
  have sq := L.sq z
  rw [hc, hs, L.tan_eq] at *
  generalize I.sin z = S at *
  generalize I.cos z = C at *
  have hw : a * C + b * S ≠ 0 := fun h => hv (by field_simp; linear_combination h)
  rw [show a + b * (S * C⁻¹) = (a * C + b * S) * C⁻¹ by field_simp,
    mul_inv (a * C + b * S), inv_inv, mul_comm (a * C + b * S)⁻¹ C]
  rw [eq_mul_inv_iff_mul_eq₀ hw]
  have i1 : 2 * a * (2 * a)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero ha)
  have i2 : 2 * b * (2 * b)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero hb)
  have i3 : (2 * a)⁻¹ * b + (2 * b)⁻¹ * a = 0 := by
    field_simp
    linear_combination hab
  generalize (2 * a)⁻¹ = A at *
  generalize (2 * b)⁻¹ = B at *
  linear_combination (C - 2 * A * (a * C + b * S)) * sq + C ^ 3 * i1 + S ^ 2 * C * i2 + 2 * S * C ^ 2 * i3

end TangentDoubleAngle

open TangentDoubleAngle in
/-- Expand the tangent reciprocal without dividing by the affine slope. -/
def rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionWithoutAffineDivisor : CalculusRule :=
  { rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction with
    id := "integration.rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionWithoutAffineDivisor"
    conditions := rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction.conditions
    result := (expand rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction 2).result
    integrals := (expand rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction 2).integrals }

theorem rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionWithoutAffineDivisor_holds_complex :
    rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionWithoutAffineDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  let L := InterpretationLaws.complex
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionWithoutAffineDivisor, TangentDoubleAngle.expand, TangentDoubleAngle.mul, TangentDoubleAngle.add, TangentDoubleAngle.inv,
    TangentDoubleAngle.affine, TangentDoubleAngle.phase, rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Toolkit.sumExpression, Toolkit.powerExpression, Toolkit.productExpression, Toolkit.variableExpression, Toolkit.integerExpression] at hc hF ⊢
  obtain ⟨ha, hb, h⟩ := TangentDoubleAngle.double_angle L.fn hc hF.1 hF.2.2
  refine ⟨hF.2.1, ⟨ha, hb⟩, ?_⟩
  simp only [mul_inv, mul_comm (2 : ℂ)⁻¹] at h
  linear_combination (((env "c" + env "d" * x) ^ 2)⁻¹) * h

open TangentDoubleAngle in
/-- Expand the tangent reciprocal without dividing by the affine slope. -/
def rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionWithoutAffineDivisor : CalculusRule :=
  { rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction with
    id := "integration.rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionWithoutAffineDivisor"
    conditions := rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction.conditions
    result := (expand rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction 1).result
    integrals := (expand rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction 1).integrals }

theorem rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionWithoutAffineDivisor_holds_complex :
    rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionWithoutAffineDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  let L := InterpretationLaws.complex
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionWithoutAffineDivisor, TangentDoubleAngle.expand, TangentDoubleAngle.mul, TangentDoubleAngle.add, TangentDoubleAngle.inv,
    TangentDoubleAngle.affine, TangentDoubleAngle.phase, rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Toolkit.sumExpression, Toolkit.powerExpression, Toolkit.productExpression, Toolkit.variableExpression, Toolkit.integerExpression] at hc hF ⊢
  obtain ⟨ha, hb, h⟩ := TangentDoubleAngle.double_angle L.fn hc hF.1 hF.2.2
  refine ⟨hF.2.1, ⟨ha, hb⟩, ?_⟩
  simp only [mul_inv, mul_comm (2 : ℂ)⁻¹] at h
  linear_combination ((env "c" + env "d" * x)⁻¹) * h

private def stationaryTangentWitness (s : String) : ℂ :=
  if s = "a" ∨ s = "c" then 1 else if s = "b" then Complex.I else 0

theorem rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction_covered_by_variants_complex :
    rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction.CoveredByVariants [] [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionWithoutAffineDivisor] .complex := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · let E := HeadInterpretation.none (α := ℂ)
    have K := PowerDerivativeLaws.complexWithHeads E
    refine ⟨E, stationaryTangentWitness, 0, by simp [HeadInterpretation.Admits], ?_⟩
    have i2 : ∃ n, intValue? (2 : ℂ) = some n := ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩
    norm_num [CoverageReading.SourceAt, rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
      HasValueOffCuts, evalWithPowers, K.pow_two, Complex.I_sq, stationaryTangentWitness,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      PrincipalDomain.complex, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, i2,
      Toolkit.sumExpression, Toolkit.powerExpression, Toolkit.productExpression, Toolkit.variableExpression, Toolkit.integerExpression]
  · intro E _ env t ⟨hc, ht⟩
    exact ⟨rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionWithoutAffineDivisor, by simp, hc, ht⟩

theorem rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction_covered_by_variants_complex :
    rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction.CoveredByVariants [] [rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionWithoutAffineDivisor] .complex := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · let E := HeadInterpretation.none (α := ℂ)
    have K := PowerDerivativeLaws.complexWithHeads E
    refine ⟨E, stationaryTangentWitness, 0, by simp [HeadInterpretation.Admits], ?_⟩
    have i2 : ∃ n, intValue? (2 : ℂ) = some n := ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩
    norm_num [CoverageReading.SourceAt, rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
      HasValueOffCuts, evalWithPowers, K.pow_two, Complex.I_sq, stationaryTangentWitness,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      PrincipalDomain.complex, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, i2,
      Toolkit.sumExpression, Toolkit.powerExpression, Toolkit.productExpression, Toolkit.variableExpression, Toolkit.integerExpression]
  · intro E _ env t ⟨hc, ht⟩
    exact ⟨rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionWithoutAffineDivisor, by simp, hc, ht⟩

end OSR.Rubi
