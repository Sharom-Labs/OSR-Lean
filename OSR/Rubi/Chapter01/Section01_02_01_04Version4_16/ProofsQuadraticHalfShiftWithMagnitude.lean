module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules021To040OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Toolkit.MagnitudeHalfShift
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Move a half power of a quadratic magnitude to a square-root denominator -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudeHalfShift

/-- Shift the power of the magnitude, leaving the original affine weights in place. -/
def rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:39"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body
  result := .var "I1"
  integrals := [("I1", shiftedWithWeight
    (add (v "a") (mul (v "c") (.pow (v "x") (i 2)))) (v "p")
    (mul (.pow (add (v "d") (mul (v "e") (v "x"))) (v "m"))
      (.pow (add (v "f") (mul (v "g") (v "x"))) (v "n"))))]
  independent := rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting.independent
  conditions := []
  priority := rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting.priority
  description := "RUBI 1.2.1.4 #39: half shift with the magnitude of the quadratic binomial"
  provenance := rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting.provenance

private theorem rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : HalfShiftLaw I P) :
    let r := rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env _ x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude, rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting, shiftedWithWeight] at hF ⊢
  read_rule at hF ⊢
  obtain ⟨hW, hQ⟩ := hF
  obtain ⟨ha, ha0, hr, hw, hp, he⟩ := S _ _ hQ
  have hs := L.root_ne_zero hr ha0
  exact ⟨⟨⟨⟨ha, hr⟩, hs⟩, hW, ⟨⟨ha, ha0⟩, hw⟩, ha, hp⟩, combine_weight hs he⟩

theorem rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude_holds_real : rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude_holds_of_laws InterpretationLaws.real half_shift_real

example :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "d" ∨ k = "f" ∨ k = "p" then 1 else 0
    TermIsDefined .real .real env rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude.body := by
  norm_num [rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude, rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude_holds_complex : rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude_holds_of_laws InterpretationLaws.complex half_shift_complex

example :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "d" ∨ k = "f" ∨ k = "p" then 1 else 0
    TermIsDefined .complex .complex env rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude.body := by
  norm_num [rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude, rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
