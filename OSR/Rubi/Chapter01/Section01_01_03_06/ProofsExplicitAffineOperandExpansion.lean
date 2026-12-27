module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules001To039
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExpandedFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Explicit expansions of a fixed operand, leaving the other factors unchanged -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Use the quotient and simple pole of the affine ratio in the monomial coordinate. -/
def rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision : CalculusRule :=
  { rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated with
    id := "integration.rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .add (.var "e") (.app1 .neg (.app2 .mul (.var "c") (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1))))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))))]
    offCutComplex := []
    description := "Use the quotient and simple pole of the affine ratio in the monomial coordinate"
    conditions := [(.ne (.var "d") (.int 0))] }

private theorem rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision_holds_of_laws
    {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) (fun env hc t hd => ?_)
  simp only [rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision, rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated] at hc hd ⊢
  have hs := hc (.ne (.var "d") (.int 0)) (by simp)
  read_rule at hs hd ⊢
  have hint : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simp only [hint, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, true_implies,
    K.pow_neg_one] at hd ⊢
  obtain ⟨⟨hW, _⟩, hy, hpole⟩ := hd
  have hn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hpole
  refine ⟨⟨hW, .inl hs, .inl hs, hy, hpole⟩, ?_⟩
  generalize P.pow t (env "n") = y at *
  generalize hD : env "c" + env "d" * y = D at hn ⊢
  field_simp
  rw [← hD]
  ring

theorem rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision_holds_real : rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision_holds_of_laws PowerDerivativeLaws.real

theorem rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision_holds_complex : rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision_holds_of_laws PowerDerivativeLaws.complex

/-- Divide the affine numerator by its constant denominator. -/
def rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator : CalculusRule :=
  { rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated with
    id := "integration.rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.app2 .mul (.var "e") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "c") (.int (-1)))) (.pow (.var "x") (.var "n"))))))]
    offCutComplex := []
    description := "Divide the affine numerator by its constant denominator"
    conditions := [(.eq (.var "d") (.int 0))] }

private theorem rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator_holds_of_laws
    {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) (fun env hc t hd => ?_)
  simp only [rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator, rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated] at hc hd ⊢
  have hs := hc (.eq (.var "d") (.int 0)) (by simp)
  read_rule at hs hd ⊢
  have hint : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simp only [hint, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, true_implies,
    K.pow_neg_one] at hd ⊢
  simp only [hs, zero_mul, add_zero] at hd ⊢
  obtain ⟨⟨hW, hy⟩, _, hpole⟩ := hd
  exact ⟨⟨hW, hpole, hpole, hy⟩, by ring⟩

theorem rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator_holds_real : rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator_holds_of_laws PowerDerivativeLaws.real

theorem rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator_holds_complex : rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator_holds_of_laws PowerDerivativeLaws.complex

/-- Use the quotient and simple pole of the affine ratio in the monomial coordinate. -/
def rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision : CalculusRule :=
  { rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated with
    id := "integration.rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .add (.var "e") (.app1 .neg (.app2 .mul (.var "c") (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1))))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))))]
    offCutComplex := []
    description := "Use the quotient and simple pole of the affine ratio in the monomial coordinate"
    conditions := [(.ne (.var "d") (.int 0))] }

private theorem rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision_holds_of_laws
    {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) (fun env hc t hd => ?_)
  simp only [rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision, rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated] at hc hd ⊢
  have hs := hc (.ne (.var "d") (.int 0)) (by simp)
  read_rule at hs hd ⊢
  have hint : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simp only [hint, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, true_implies,
    K.pow_neg_one] at hd ⊢
  obtain ⟨⟨hW, _⟩, hy, hpole⟩ := hd
  have hn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hpole
  refine ⟨⟨hW, .inl hs, .inl hs, hy, hpole⟩, ?_⟩
  generalize P.pow t (env "n") = y at *
  generalize hD : env "c" + env "d" * y = D at hn ⊢
  field_simp
  rw [← hD]
  ring

theorem rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision_holds_real : rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision_holds_of_laws PowerDerivativeLaws.real

theorem rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision_holds_complex : rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithAffineDivision_holds_of_laws PowerDerivativeLaws.complex

/-- Divide the affine numerator by its constant denominator. -/
def rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator : CalculusRule :=
  { rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated with
    id := "integration.rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.app2 .mul (.var "e") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "c") (.int (-1)))) (.pow (.var "x") (.var "n"))))))]
    offCutComplex := []
    description := "Divide the affine numerator by its constant denominator"
    conditions := [(.eq (.var "d") (.int 0))] }

private theorem rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator_holds_of_laws
    {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) (fun env hc t hd => ?_)
  simp only [rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator, rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated] at hc hd ⊢
  have hs := hc (.eq (.var "d") (.int 0)) (by simp)
  read_rule at hs hd ⊢
  have hint : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simp only [hint, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, true_implies,
    K.pow_neg_one] at hd ⊢
  simp only [hs, zero_mul, add_zero] at hd ⊢
  obtain ⟨⟨hW, hy⟩, _, hpole⟩ := hd
  exact ⟨⟨hW, hpole, hpole, hy⟩, by ring⟩

theorem rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator_holds_real : rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator_holds_of_laws PowerDerivativeLaws.real

theorem rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator_holds_complex : rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedWithConstantDenominator_holds_of_laws PowerDerivativeLaws.complex

end OSR.Rubi
