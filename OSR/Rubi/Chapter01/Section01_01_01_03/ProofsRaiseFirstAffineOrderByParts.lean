module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules030To069WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Integration by parts on a single affine power in the triple product -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Keep only the nonzero factors in the recurrence denominator. -/
def rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm with
    id := "integration.rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:30"
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator.conditions
      rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator.body
      rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator.result rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator])
  have hm := hcs (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator])
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hb hm
  simp [rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator, rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm, Toolkit.linearCPlusDTimesX, Toolkit.threeLinearPowersByPartsBoundaryTerm,
    Toolkit.negativeReciprocalOfBTimesMPlusOne, Toolkit.reciprocalOfBTimesMPlusOne,
    Toolkit.threeLinearPowersByPartsRemainingIntegrand, Toolkit.derivativeOfLinearPower,
    Toolkit.powerMPlusOneOfLinearAB, Toolkit.productOfLinearPowersNAndP, Toolkit.linearExpression,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  have hEi := hE.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hEi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_affine_pow_div hAi.self_of_nhds).mul
    ((K.hasDerivAt_affine_pow_div hC.self_of_nhds).mul (K.hasDerivAt_affine_pow_div hE.self_of_nhds)))).const_mul
    ((b * (m + 1))⁻¹)).add (h1.const_mul (-(b * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq_pow_mul_zpow (1) hA0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq_pow_mul_zpow (-1) hC0
    (show n + -1 = n + ((-1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-1) hE0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (a + b * t) m = U, P.pow (c + d * t) n = V, P.pow (e + f * t) p = W
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * t = Az at hA0 ⊢
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  field_simp
  ring

theorem rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator_holds_real : rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

example :
    let env : String → ℝ := fun k =>
      if k ∈ ["n", "p", "x"] then 0 else if k = "m" then 1/3 else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator.body := by
  norm_num [rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator, rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff,
    Toolkit.productOfThreeLinearPowers, Toolkit.linearExpression, Toolkit.productOfLinearPowersNAndP]

theorem rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator_holds_complex : rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

example :
    let env : String → ℂ := fun k =>
      if k ∈ ["n", "p", "x"] then 0 else if k = "m" then 1/3 else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator.body := by
  norm_num [rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsFormWithBoundaryDenominator, rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    Toolkit.productOfThreeLinearPowers, Toolkit.linearExpression, Toolkit.productOfLinearPowersNAndP]

end OSR.Rubi
