module

public import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsReductions
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # The literal order divisor cannot vanish -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The reciprocal in the written result is undefined at order `p = -1`,
regardless of the other coefficients and primitive values. -/
theorem rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted_order_divisor_ne_zero_of_result_defined
    {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → K)
    (h : DefinedWithPowers I P env rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.result) :
    env "p" + 1 ≠ 0 := by
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm] at h
  read_rule at h
  intro hz
  simp_all

end OSR.Rubi
