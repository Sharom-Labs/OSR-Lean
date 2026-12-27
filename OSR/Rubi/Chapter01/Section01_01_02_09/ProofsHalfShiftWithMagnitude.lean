module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To027WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.MagnitudeHalfShift
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Half shifts that keep the sign or phase of the affine power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudeHalfShift

/-- Shift the half power of the magnitude, preserving the original domain. -/
def rubi01_01_02_09Rule023HalfShiftWithMagnitude : CalculusRule where
  id := "integration.rubi01_01_02_09Rule023HalfShiftWithMagnitude"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:105"
  shape := .antiderivRec; x := "x"
  body := rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.body
  result := .var "I1"
  integrals := [("I1", shifted (add (v "d") (mul (v "e") (v "x"))) (v "m") (sqrt (add (v "f") (mul (v "g") (v "x")))) (add (v "a") (mul (v "c") (.pow (v "x") (i 2)))))]
  independent := rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.independent
  conditions := []
  priority := rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.priority
  description := "RUBI 1.1.2.9 #105: half shift with the magnitude of the affine base"
  provenance := rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.provenance

private theorem rubi01_01_02_09Rule023HalfShiftWithMagnitude_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : HalfShiftLaw I P) :
    let r := rubi01_01_02_09Rule023HalfShiftWithMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env _ x hF => ?_
  simp only [rubi01_01_02_09Rule023HalfShiftWithMagnitude, rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting, shifted] at hF ⊢
  read_rule at hF ⊢
  obtain ⟨hA, hB, hden⟩ := hF
  obtain ⟨ha, ha0, hr, hw, hp, he⟩ := S _ _ hA
  have hs := L.root_ne_zero hr ha0
  have hb0 : I.root (env "f" + env "g" * x) 2 ≠ 0 := fun h => hden (by rw [h, zero_mul])
  have hc0 : env "a" + env "c" * x ^ 2 ≠ 0 := fun h => hden (by rw [h, mul_zero])
  refine ⟨⟨⟨⟨⟨ha, hr⟩, hB⟩, mul_ne_zero hs hb0⟩,
    ⟨⟨⟨ha, ha0⟩, hw⟩, ⟨ha, hp⟩, hc0⟩⟩, ?_⟩
  exact combine hs he

theorem rubi01_01_02_09Rule023HalfShiftWithMagnitude_holds_real : rubi01_01_02_09Rule023HalfShiftWithMagnitude.HoldsForAllExponents .real :=
  rubi01_01_02_09Rule023HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.real half_shift_real

example :
    let env : String → ℝ := fun k => if k = "d" then -1 else if k = "f" ∨ k = "a" ∨ k = "m" then 1 else 0
    TermIsDefined .real .real env rubi01_01_02_09Rule023HalfShiftWithMagnitude.body := by
  norm_num [rubi01_01_02_09Rule023HalfShiftWithMagnitude, rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, ComplexFunctions.sqrt, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

theorem rubi01_01_02_09Rule023HalfShiftWithMagnitude_holds_complex : rubi01_01_02_09Rule023HalfShiftWithMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_09Rule023HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.complex half_shift_complex

example :
    let env : String → ℂ := fun k => if k = "d" then -1 else if k = "f" ∨ k = "a" ∨ k = "m" then 1 else 0
    TermIsDefined .complex .complex env rubi01_01_02_09Rule023HalfShiftWithMagnitude.body := by
  norm_num [rubi01_01_02_09Rule023HalfShiftWithMagnitude, rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, ComplexFunctions.sqrt, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
