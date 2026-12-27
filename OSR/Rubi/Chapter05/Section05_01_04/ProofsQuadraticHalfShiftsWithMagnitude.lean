module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules039To060OfXPowerOverSqrtQuadraticBinomialAndGeneralForms
public import OSR.Toolkit.MagnitudeHalfShift
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Shift half a power on the magnitude of the quadratic under inverse-sine weights -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudeHalfShift

namespace InverseSineHalfShift04

abbrev q := add (v "d") (mul (v "e") (.pow (v "x") (i 2)))
abbrev firstWeight := Expr.pow (mul (v "f") (v "x")) (v "m")
abbrev inverseSineWeight (cosine : Bool) := Expr.pow
  (add (v "a") (mul (v "b") (.app1 (if cosine then .arccos else .arcsin) (mul (v "c") (v "x"))))) (v "n")
abbrev weight (cosine : Bool) := mul firstWeight (inverseSineWeight cosine)
abbrev raised (cosine : Bool) := shiftedWithWeight q (v "p") (weight cosine)

end InverseSineHalfShift04

open InverseSineHalfShift04

/-- Move a square root on the magnitude and leave the quadratic phase unchanged. -/
def rubi05_01_04Rule049HalfShiftWithMagnitude : CalculusRule where
  id := "integration.rubi05_01_04Rule049HalfShiftWithMagnitude"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:43"
  shape := .antiderivRec; x := "x"
  body := rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.body
  result := .var "I1"
  integrals := [("I1", raised false)]
  independent := rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.independent
  conditions := []
  priority := rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.priority
  description := "RUBI 5.1.4 #43: shift a half power on the positive magnitude"
  provenance := rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.provenance

private theorem rubi05_01_04Rule049HalfShiftWithMagnitude_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : HalfShiftLaw I P) :
    let r := rubi05_01_04Rule049HalfShiftWithMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env _ x hF => ?_
  simp only [rubi05_01_04Rule049HalfShiftWithMagnitude, rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, raised, shiftedWithWeight, q, weight, firstWeight, inverseSineWeight, ite_true, ite_false, Bool.false_eq_true] at hF ⊢
  read_rule at hF ⊢
  obtain ⟨⟨hW, hQ⟩, hT⟩ := hF
  obtain ⟨ha, ha0, hr, hp, hn, he⟩ := S _ _ hQ
  have hs := L.root_ne_zero hr ha0
  refine ⟨⟨⟨⟨ha, hr⟩, hs⟩, ⟨hW, hT⟩, ⟨⟨ha, ha0⟩, hp⟩, ha, hn⟩, ?_⟩
  generalize P.pow (env "f" * x) (env "m") = W
  generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * x)) (env "n") = T
  rw [combine_weight hs he]
  ring

theorem rubi05_01_04Rule049HalfShiftWithMagnitude_holds_real : rubi05_01_04Rule049HalfShiftWithMagnitude.HoldsForAllExponents .real :=
  rubi05_01_04Rule049HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.real half_shift_real

example :
    let env : String → ℝ := fun k => if k = "d" then -4 else if k = "f" ∨ k = "x" ∨ k = "a" ∨ k = "p" then 1 else 0
    TermIsDefined .real .real env rubi05_01_04Rule049HalfShiftWithMagnitude.body := by
  norm_num [rubi05_01_04Rule049HalfShiftWithMagnitude, rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  exact ⟨1, by norm_num⟩

theorem rubi05_01_04Rule049HalfShiftWithMagnitude_holds_complex : rubi05_01_04Rule049HalfShiftWithMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_04Rule049HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.complex half_shift_complex

example :
    let env : String → ℂ := fun k => if k = "d" then -4 else if k = "f" ∨ k = "x" ∨ k = "a" ∨ k = "p" then 1 else 0
    TermIsDefined .complex .complex env rubi05_01_04Rule049HalfShiftWithMagnitude.body := by
  norm_num [rubi05_01_04Rule049HalfShiftWithMagnitude, rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  exact ⟨1, by norm_num⟩


/-- Move a square root on the magnitude and leave the quadratic phase unchanged. -/
def rubi05_01_04Rule050HalfShiftWithMagnitude : CalculusRule where
  id := "integration.rubi05_01_04Rule050HalfShiftWithMagnitude"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:44"
  shape := .antiderivRec; x := "x"
  body := rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.body
  result := .var "I1"
  integrals := [("I1", raised true)]
  independent := rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.independent
  conditions := []
  priority := rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.priority
  description := "RUBI 5.1.4 #44: shift a half power on the positive magnitude"
  provenance := rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.provenance

private theorem rubi05_01_04Rule050HalfShiftWithMagnitude_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : HalfShiftLaw I P) :
    let r := rubi05_01_04Rule050HalfShiftWithMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env _ x hF => ?_
  simp only [rubi05_01_04Rule050HalfShiftWithMagnitude, rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, raised, shiftedWithWeight, q, weight, firstWeight, inverseSineWeight, ite_true, ite_false, Bool.false_eq_true] at hF ⊢
  read_rule at hF ⊢
  obtain ⟨⟨hW, hQ⟩, hT⟩ := hF
  obtain ⟨ha, ha0, hr, hp, hn, he⟩ := S _ _ hQ
  have hs := L.root_ne_zero hr ha0
  refine ⟨⟨⟨⟨ha, hr⟩, hs⟩, ⟨hW, hT⟩, ⟨⟨ha, ha0⟩, hp⟩, ha, hn⟩, ?_⟩
  generalize P.pow (env "f" * x) (env "m") = W
  generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * x)) (env "n") = T
  rw [combine_weight hs he]
  ring

theorem rubi05_01_04Rule050HalfShiftWithMagnitude_holds_real : rubi05_01_04Rule050HalfShiftWithMagnitude.HoldsForAllExponents .real :=
  rubi05_01_04Rule050HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.real half_shift_real

example :
    let env : String → ℝ := fun k => if k = "d" then -4 else if k = "f" ∨ k = "x" ∨ k = "a" ∨ k = "p" then 1 else 0
    TermIsDefined .real .real env rubi05_01_04Rule050HalfShiftWithMagnitude.body := by
  norm_num [rubi05_01_04Rule050HalfShiftWithMagnitude, rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  exact ⟨1, by norm_num⟩

theorem rubi05_01_04Rule050HalfShiftWithMagnitude_holds_complex : rubi05_01_04Rule050HalfShiftWithMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_04Rule050HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.complex half_shift_complex

example :
    let env : String → ℂ := fun k => if k = "d" then -4 else if k = "f" ∨ k = "x" ∨ k = "a" ∨ k = "p" then 1 else 0
    TermIsDefined .complex .complex env rubi05_01_04Rule050HalfShiftWithMagnitude.body := by
  norm_num [rubi05_01_04Rule050HalfShiftWithMagnitude, rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
