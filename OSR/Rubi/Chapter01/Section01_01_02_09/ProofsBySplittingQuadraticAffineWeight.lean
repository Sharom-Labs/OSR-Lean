module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To027WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules038To065OfQuadraticBinomialPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.Toolkit

@[expose] public section

/-!
# Split the linear weight in an affine coordinate

Write `f + g*x = (f - g*d/e) + (g/e)*(d + e*x)`. The two residuals
retain the original quadratic power and have no affine weight. No resultant
appears in the coefficients, and no branches are merged at a common root.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Remove the affine weight without imposing a nonzero resultant. -/
def rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight : CalculusRule :=
  {rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "BySplittingAffineWeight"
    result := (.app2 .add (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "g") (.var "d")) (.pow (.var "e") (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
    conditions := [.ne (.var "e") (.int 0)] }

private theorem split_power_weight {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight.conditions
      rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight.body rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight.result rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight, rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  obtain ⟨hU, hQ⟩ := hF
  have hM := hU.mono fun _ hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ h₁ h₂ => ⟨by tauto, ?_⟩⟩
  refine ((h₁.const_mul _).add (h₂.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one m (K.ne_zero _ _ hU.self_of_nhds)]
  generalize P.pow (d + e * t) m = X, P.pow (a + c * t ^ 2) p = Y
  field_simp [hcs]
  ring

theorem rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight_holds_real :
    rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight.HoldsForAllExponents .real :=
  split_power_weight FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight_holds_complex :
    rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| split_power_weight FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Remove the affine weight without imposing a nonzero resultant. -/
def rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionBySplittingAffineWeight : CalculusRule :=
  {rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction with
    id := rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction.id ++ "BySplittingAffineWeight"
    result := (.app2 .add (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "g") (.var "d")) (.pow (.var "e") (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
    conditions := [.ne (.var "e") (.int 0)] }

private theorem split_reciprocal_weight {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionBySplittingAffineWeight.conditions
      rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionBySplittingAffineWeight.body rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionBySplittingAffineWeight.result rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionBySplittingAffineWeight.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionBySplittingAffineWeight, rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m at *
  obtain ⟨hU, hQ⟩ := hF
  have hM := hU.mono fun _ hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ h₁ h₂ => ⟨by tauto, ?_⟩⟩
  refine ((h₁.const_mul _).add (h₂.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one m (K.ne_zero _ _ hU.self_of_nhds)]
  generalize P.pow (d + e * t) m = X, (a + c * t ^ 2)⁻¹ = Y
  field_simp [hcs]
  ring

theorem rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionBySplittingAffineWeight_holds_real :
    rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionBySplittingAffineWeight.HoldsForAllExponents .real :=
  split_reciprocal_weight FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionBySplittingAffineWeight_holds_complex :
    rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionBySplittingAffineWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| split_reciprocal_weight FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Remove the affine weight without imposing a nonzero resultant. -/
def rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight : CalculusRule :=
  {rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "BySplittingAffineWeight"
    result := (.app2 .add (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "g") (.var "d")) (.pow (.var "e") (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
    conditions := [.ne (.var "e") (.int 0)] }

theorem rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight_holds_real :
    rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight.HoldsForAllExponents .real :=
  split_power_weight FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight_holds_complex :
    rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| split_power_weight FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Remove the affine weight without imposing a nonzero resultant. -/
def rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight : CalculusRule :=
  {rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "BySplittingAffineWeight"
    result := (.app2 .add (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "g") (.var "d")) (.pow (.var "e") (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
    conditions := [.ne (.var "e") (.int 0)] }

theorem rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight_holds_real :
    rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight.HoldsForAllExponents .real :=
  split_power_weight FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight_holds_complex :
    rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| split_power_weight FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Remove the affine weight without imposing a nonzero resultant. -/
def rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight : CalculusRule :=
  {rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "BySplittingAffineWeight"
    result := (.app2 .add (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "g") (.var "d")) (.pow (.var "e") (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
    conditions := [.ne (.var "e") (.int 0)] }

theorem rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight_holds_real :
    rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight.HoldsForAllExponents .real :=
  split_power_weight FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight_holds_complex :
    rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionBySplittingAffineWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| split_power_weight FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
