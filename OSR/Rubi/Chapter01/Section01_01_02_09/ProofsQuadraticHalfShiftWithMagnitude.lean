module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules066To090WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.MagnitudeHalfShift
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Move a half power of a quadratic magnitude to a square-root denominator -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudeHalfShift

/-- Shift the power of the magnitude, leaving the original affine weights in place. -/
def rubi01_01_02_09Rule075QuadraticHalfShiftWithMagnitude : CalculusRule where
  id := "integration.rubi01_01_02_09Rule075QuadraticHalfShiftWithMagnitude"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:145"
  shape := .antiderivRec; x := "x"
  body := rubi01_01_02_09Rule075TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body
  result := .var "I1"
  integrals := [("I1", shiftedWithWeight
    (add (v "a") (mul (v "c") (.pow (v "x") (i 2)))) (v "p")
    (mul (.pow (add (v "d") (mul (v "e") (v "x"))) (v "m"))
      (.pow (add (v "f") (mul (v "g") (v "x"))) (v "n"))))]
  independent := rubi01_01_02_09Rule075TwoLinearPowersTimesQuadraticBinomialPowerRewriting.independent
  conditions := []
  priority := rubi01_01_02_09Rule075TwoLinearPowersTimesQuadraticBinomialPowerRewriting.priority
  description := "RUBI 1.1.2.9 #145: half shift with the magnitude of the quadratic binomial"
  provenance := rubi01_01_02_09Rule075TwoLinearPowersTimesQuadraticBinomialPowerRewriting.provenance

private theorem rubi01_01_02_09Rule075QuadraticHalfShiftWithMagnitude_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : HalfShiftLaw I P) :
    let r := rubi01_01_02_09Rule075QuadraticHalfShiftWithMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env _ x hF => ?_
  simp only [rubi01_01_02_09Rule075QuadraticHalfShiftWithMagnitude, rubi01_01_02_09Rule075TwoLinearPowersTimesQuadraticBinomialPowerRewriting, shiftedWithWeight] at hF ⊢
  read_rule at hF ⊢
  obtain ⟨hW, hQ⟩ := hF
  obtain ⟨ha, ha0, hr, hw, hp, he⟩ := S _ _ hQ
  have hs := L.root_ne_zero hr ha0
  exact ⟨⟨⟨⟨ha, hr⟩, hs⟩, hW, ⟨⟨ha, ha0⟩, hw⟩, ha, hp⟩, combine_weight hs he⟩

theorem rubi01_01_02_09Rule075QuadraticHalfShiftWithMagnitude_holds_real : rubi01_01_02_09Rule075QuadraticHalfShiftWithMagnitude.HoldsForAllExponents .real :=
  rubi01_01_02_09Rule075QuadraticHalfShiftWithMagnitude_holds_of_laws InterpretationLaws.real half_shift_real

example :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "d" ∨ k = "f" ∨ k = "p" then 1 else 0
    TermIsDefined .real .real env rubi01_01_02_09Rule075QuadraticHalfShiftWithMagnitude.body := by
  norm_num [rubi01_01_02_09Rule075QuadraticHalfShiftWithMagnitude, rubi01_01_02_09Rule075TwoLinearPowersTimesQuadraticBinomialPowerRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

theorem rubi01_01_02_09Rule075QuadraticHalfShiftWithMagnitude_holds_complex : rubi01_01_02_09Rule075QuadraticHalfShiftWithMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_09Rule075QuadraticHalfShiftWithMagnitude_holds_of_laws InterpretationLaws.complex half_shift_complex

example :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "d" ∨ k = "f" ∨ k = "p" then 1 else 0
    TermIsDefined .complex .complex env rubi01_01_02_09Rule075QuadraticHalfShiftWithMagnitude.body := by
  norm_num [rubi01_01_02_09Rule075QuadraticHalfShiftWithMagnitude, rubi01_01_02_09Rule075TwoLinearPowersTimesQuadraticBinomialPowerRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
