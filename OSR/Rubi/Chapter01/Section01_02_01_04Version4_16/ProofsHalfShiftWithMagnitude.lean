module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules041To066OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules094To109OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Toolkit.MagnitudeHalfShift
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Half shifts that keep the sign or phase of the affine power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudeHalfShift

/-- Shift the half power of the magnitude, preserving the original domain. -/
def rubi01_02_01_04Version4_16Rule061HalfShiftWithMagnitude : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule061HalfShiftWithMagnitude"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:61"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.body
  result := .var "I1"
  integrals := [("I1", shifted (add (v "d") (mul (v "e") (v "x"))) (v "m") (sqrt (add (v "f") (mul (v "g") (v "x")))) (add (add (v "a") (mul (v "b") (v "x"))) (mul (v "c") (.pow (v "x") (i 2)))))]
  independent := rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.independent
  conditions := []
  priority := rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.priority
  description := "RUBI 1.2.1.4 #61: half shift with the magnitude of the affine base"
  provenance := rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.provenance

private theorem rubi01_02_01_04Version4_16Rule061HalfShiftWithMagnitude_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : HalfShiftLaw I P) :
    let r := rubi01_02_01_04Version4_16Rule061HalfShiftWithMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env _ x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule061HalfShiftWithMagnitude, rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting, shifted] at hF ⊢
  read_rule at hF ⊢
  obtain ⟨hA, hB, hden⟩ := hF
  obtain ⟨ha, ha0, hr, hw, hp, he⟩ := S _ _ hA
  have hs := L.root_ne_zero hr ha0
  have hb0 : I.root (env "f" + env "g" * x) 2 ≠ 0 := fun h => hden (by rw [h, zero_mul])
  have hc0 : env "a" + env "b" * x + env "c" * x ^ 2 ≠ 0 := fun h => hden (by rw [h, mul_zero])
  refine ⟨⟨⟨⟨⟨ha, hr⟩, hB⟩, mul_ne_zero hs hb0⟩,
    ⟨⟨⟨ha, ha0⟩, hw⟩, ⟨ha, hp⟩, hc0⟩⟩, ?_⟩
  exact combine hs he

theorem rubi01_02_01_04Version4_16Rule061HalfShiftWithMagnitude_holds_real : rubi01_02_01_04Version4_16Rule061HalfShiftWithMagnitude.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule061HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.real half_shift_real

example :
    let env : String → ℝ := fun k => if k = "d" then -1 else if k = "f" ∨ k = "a" ∨ k = "m" then 1 else 0
    TermIsDefined .real .real env rubi01_02_01_04Version4_16Rule061HalfShiftWithMagnitude.body := by
  norm_num [rubi01_02_01_04Version4_16Rule061HalfShiftWithMagnitude, rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, ComplexFunctions.sqrt, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_01_04Version4_16Rule061HalfShiftWithMagnitude_holds_complex : rubi01_02_01_04Version4_16Rule061HalfShiftWithMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule061HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.complex half_shift_complex

example :
    let env : String → ℂ := fun k => if k = "d" then -1 else if k = "f" ∨ k = "a" ∨ k = "m" then 1 else 0
    TermIsDefined .complex .complex env rubi01_02_01_04Version4_16Rule061HalfShiftWithMagnitude.body := by
  norm_num [rubi01_02_01_04Version4_16Rule061HalfShiftWithMagnitude, rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, ComplexFunctions.sqrt, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

/-- Shift the half power of the magnitude, preserving the original domain. -/
def rubi01_02_01_04Version4_16Rule062HalfShiftWithMagnitude : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule062HalfShiftWithMagnitude"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:62"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.body
  result := .var "I1"
  integrals := [("I1", shifted (add (v "d") (mul (v "e") (v "x"))) (v "m") (sqrt (add (v "f") (mul (v "g") (v "x")))) (add (v "a") (mul (v "c") (.pow (v "x") (i 2)))))]
  independent := rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.independent
  conditions := []
  priority := rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.priority
  description := "RUBI 1.2.1.4 #62: half shift with the magnitude of the affine base"
  provenance := rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.provenance

private theorem rubi01_02_01_04Version4_16Rule062HalfShiftWithMagnitude_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : HalfShiftLaw I P) :
    let r := rubi01_02_01_04Version4_16Rule062HalfShiftWithMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env _ x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule062HalfShiftWithMagnitude, rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting, shifted] at hF ⊢
  read_rule at hF ⊢
  obtain ⟨hA, hB, hden⟩ := hF
  obtain ⟨ha, ha0, hr, hw, hp, he⟩ := S _ _ hA
  have hs := L.root_ne_zero hr ha0
  have hb0 : I.root (env "f" + env "g" * x) 2 ≠ 0 := fun h => hden (by rw [h, zero_mul])
  have hc0 : env "a" + env "c" * x ^ 2 ≠ 0 := fun h => hden (by rw [h, mul_zero])
  refine ⟨⟨⟨⟨⟨ha, hr⟩, hB⟩, mul_ne_zero hs hb0⟩,
    ⟨⟨⟨ha, ha0⟩, hw⟩, ⟨ha, hp⟩, hc0⟩⟩, ?_⟩
  exact combine hs he

theorem rubi01_02_01_04Version4_16Rule062HalfShiftWithMagnitude_holds_real : rubi01_02_01_04Version4_16Rule062HalfShiftWithMagnitude.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule062HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.real half_shift_real

example :
    let env : String → ℝ := fun k => if k = "d" then -1 else if k = "f" ∨ k = "a" ∨ k = "m" then 1 else 0
    TermIsDefined .real .real env rubi01_02_01_04Version4_16Rule062HalfShiftWithMagnitude.body := by
  norm_num [rubi01_02_01_04Version4_16Rule062HalfShiftWithMagnitude, rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, ComplexFunctions.sqrt, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_01_04Version4_16Rule062HalfShiftWithMagnitude_holds_complex : rubi01_02_01_04Version4_16Rule062HalfShiftWithMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule062HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.complex half_shift_complex

example :
    let env : String → ℂ := fun k => if k = "d" then -1 else if k = "f" ∨ k = "a" ∨ k = "m" then 1 else 0
    TermIsDefined .complex .complex env rubi01_02_01_04Version4_16Rule062HalfShiftWithMagnitude.body := by
  norm_num [rubi01_02_01_04Version4_16Rule062HalfShiftWithMagnitude, rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, ComplexFunctions.sqrt, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

/-- Shift the half power of the magnitude, preserving the original domain. -/
def rubi01_02_01_04Version4_16Rule102HalfShiftWithMagnitude : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule102HalfShiftWithMagnitude"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:102"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.body
  result := .var "I1"
  integrals := [("I1", shifted (add (v "f") (mul (v "g") (v "x"))) (v "n") (sqrt (add (add (v "a") (mul (v "b") (v "x"))) (mul (v "c") (.pow (v "x") (i 2))))) (add (v "d") (mul (v "e") (v "x"))))]
  independent := rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.independent
  conditions := []
  priority := rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.priority
  description := "RUBI 1.2.1.4 #102: half shift with the magnitude of the affine base"
  provenance := rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.provenance

private theorem rubi01_02_01_04Version4_16Rule102HalfShiftWithMagnitude_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : HalfShiftLaw I P) :
    let r := rubi01_02_01_04Version4_16Rule102HalfShiftWithMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env _ x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule102HalfShiftWithMagnitude, rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting, shifted] at hF ⊢
  read_rule at hF ⊢
  obtain ⟨hA, hB, hden⟩ := hF
  obtain ⟨ha, ha0, hr, hw, hp, he⟩ := S _ _ hA
  have hs := L.root_ne_zero hr ha0
  have hb0 : I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2 ≠ 0 := fun h => hden (by rw [h, mul_zero])
  have hc0 : env "d" + env "e" * x ≠ 0 := fun h => hden (by rw [h, zero_mul])
  refine ⟨⟨⟨⟨⟨ha, hr⟩, hB⟩, mul_ne_zero hs hb0⟩,
    ⟨⟨⟨ha, ha0⟩, hw⟩, ⟨ha, hp⟩, hc0⟩⟩, ?_⟩
  rw [mul_comm (env "d" + env "e" * x) (I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2)]
  exact combine hs he

theorem rubi01_02_01_04Version4_16Rule102HalfShiftWithMagnitude_holds_real : rubi01_02_01_04Version4_16Rule102HalfShiftWithMagnitude.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule102HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.real half_shift_real

example :
    let env : String → ℝ := fun k => if k = "f" then -1 else if k = "d" ∨ k = "a" ∨ k = "n" then 1 else 0
    TermIsDefined .real .real env rubi01_02_01_04Version4_16Rule102HalfShiftWithMagnitude.body := by
  norm_num [rubi01_02_01_04Version4_16Rule102HalfShiftWithMagnitude, rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, ComplexFunctions.sqrt, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_01_04Version4_16Rule102HalfShiftWithMagnitude_holds_complex : rubi01_02_01_04Version4_16Rule102HalfShiftWithMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule102HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.complex half_shift_complex

example :
    let env : String → ℂ := fun k => if k = "f" then -1 else if k = "d" ∨ k = "a" ∨ k = "n" then 1 else 0
    TermIsDefined .complex .complex env rubi01_02_01_04Version4_16Rule102HalfShiftWithMagnitude.body := by
  norm_num [rubi01_02_01_04Version4_16Rule102HalfShiftWithMagnitude, rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, ComplexFunctions.sqrt, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
