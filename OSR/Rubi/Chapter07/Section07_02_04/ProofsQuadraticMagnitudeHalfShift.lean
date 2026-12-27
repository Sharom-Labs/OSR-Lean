module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules001To055
public import OSR.Toolkit.MagnitudeHalfShift
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

/-! # Shift the quadratic magnitude without discarding its phase -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudeHalfShift

/-- Move half a power into a square-root denominator while preserving the phase of the quadratic. -/
def rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShift : CalculusRule :=
  let Q := add (v "d") (mul (v "e") (.pow (v "x") (i 2)))
  let A := add (v "a") (mul (v "b") (.app1 .arccosh (mul (v "c") (v "x"))))
  { rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting with
    id := "integration.rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShift"
    conditions := []
    integrals := [("I1", shiftedWithWeight Q (v "p")
      (mul (.pow (mul (v "f") (v "x")) (v "m")) (.pow A (v "n"))))]
    description := "Shift the quadratic magnitude by half and retain its phase" }

private theorem rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShift_holds_of_laws
    {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : HalfShiftLaw I P) :
    let r := rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShift
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env _ x hF => ?_
  simp only [rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShift, rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting, shiftedWithWeight] at hF ⊢
  read_rule at hF ⊢
  obtain ⟨⟨hm, hQ⟩, hA⟩ := hF
  obtain ⟨ha, ha0, hr, hw, hp, he⟩ := S _ _ hQ
  have hs := L.root_ne_zero hr ha0
  refine ⟨⟨⟨⟨ha, hr⟩, hs⟩, ⟨hm, hA⟩, ⟨⟨ha, ha0⟩, hw⟩, ha, hp⟩, ?_⟩
  rw [he]
  field_simp

theorem rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShift_holds_real :
    rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShift.HoldsForAllExponents .real :=
  rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShift_holds_of_laws .real half_shift_real

theorem rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShift_holds_complex :
    rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShift.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShift_holds_of_laws .complex half_shift_complex

end OSR.Rubi
