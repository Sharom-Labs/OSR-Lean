module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To016WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules008To024WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.Toolkit

@[expose] public section

/-!
# Affine power reductions with no determinant divisor

Split the affine weight in the coordinate of the first powered factor.
Both residuals then have only three powered factors; the only divisor is
the nonzero slope of the coordinate used for the split.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Split the affine weight in the first powered coordinate, retaining only its nonzero slope and removing the determinant requirements. -/
def rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight : CalculusRule :=
  {rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction.id ++ "BySplittingAffineWeight"
    result := (.app2 .add (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "h") (.var "a")) (.pow (.var "b") (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "h") (.pow (.var "b") (.int (-1)))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))))]
    conditions := [.ne (.var "b") (.int 0)] }

private theorem apply_weighted {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight.conditions rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight.body
      rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight.result rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "m" = m, env "n" = n, env "p" = p, env "g" = g, env "h" = h at *
  obtain ⟨⟨hU, hV⟩, hW⟩ := hF
  have hM := hU.mono fun _ hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ h₁ h₂ => ⟨by tauto, ?_⟩⟩
  refine ((h₁.const_mul _).add (h₂.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one m (K.ne_zero _ _ hU.self_of_nhds)]
  generalize P.pow (a + b * t) m = X, P.pow (c + d * t) n = Y, P.pow (e + f * t) p = Z
  field_simp [hcs]
  ring

theorem rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight_holds_real :
    rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight.HoldsForAllExponents .real :=
  apply_weighted FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight_holds_complex :
    rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_weighted FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Split the affine weight in the first powered coordinate, retaining only its nonzero slope and removing the determinant requirements. -/
def rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight : CalculusRule :=
  {rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReduction.id ++ "BySplittingAffineWeight"
    result := (.app2 .add (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "h") (.var "a")) (.pow (.var "b") (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "h") (.pow (.var "b") (.int (-1)))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))))]
    conditions := [.ne (.var "b") (.int 0)] }

theorem rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight_holds_real :
    rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight.HoldsForAllExponents .real :=
  apply_weighted FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight_holds_complex :
    rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_weighted FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Split the affine weight in the first powered coordinate, retaining only its nonzero slope and removing the determinant requirements. -/
def rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight : CalculusRule :=
  {rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction.id ++ "BySplittingAffineWeight"
    result := (.app2 .add (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "h") (.var "a")) (.pow (.var "b") (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "h") (.pow (.var "b") (.int (-1)))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))))]
    conditions := [.ne (.var "b") (.int 0)] }

theorem rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight_holds_real :
    rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight.HoldsForAllExponents .real :=
  apply_weighted FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight_holds_complex :
    rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_weighted FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Split the affine weight in the first powered coordinate, retaining only its nonzero slope and removing the determinant requirements. -/
def rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight : CalculusRule :=
  {rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReduction.id ++ "BySplittingAffineWeight"
    result := (.app2 .add (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "h") (.var "a")) (.pow (.var "b") (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "h") (.pow (.var "b") (.int (-1)))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))))]
    conditions := [.ne (.var "b") (.int 0)] }

theorem rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight_holds_real :
    rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight.HoldsForAllExponents .real :=
  apply_weighted FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight_holds_complex :
    rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_weighted FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Split the affine weight in the first powered coordinate, retaining only its nonzero slope and removing the determinant requirements. -/
def rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight : CalculusRule :=
  {rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReduction.id ++ "BySplittingAffineWeight"
    result := (.app2 .add (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "h") (.var "a")) (.pow (.var "b") (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "h") (.pow (.var "b") (.int (-1)))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))))]
    conditions := [.ne (.var "b") (.int 0)] }

theorem rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight_holds_real :
    rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight.HoldsForAllExponents .real :=
  apply_weighted FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight_holds_complex :
    rubi01_01_01_04Version4_16Rule009ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_weighted FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Split the affine weight in the first powered coordinate, retaining only its nonzero slope and removing the determinant requirements. -/
def rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight : CalculusRule :=
  {rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReduction.id ++ "BySplittingAffineWeight"
    result := (.app2 .add (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "h") (.var "a")) (.pow (.var "b") (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "h") (.pow (.var "b") (.int (-1)))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))))]
    conditions := [.ne (.var "b") (.int 0)] }

theorem rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight_holds_real :
    rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight.HoldsForAllExponents .real :=
  apply_weighted FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight_holds_complex :
    rubi01_01_01_04Version4_16Rule014ThreeLinearPowersTimesLinearReductionBySplittingAffineWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_weighted FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
