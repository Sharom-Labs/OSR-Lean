module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To024WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules093To118WithPowersOfLinear
public import OSR.Toolkit.MagnitudeHalfShift
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-!
# Move a half power to a square-root denominator without cutting the affine base

Replace `u` by its positive magnitude `r` in the half shift, keeping the phase power `(u/r)^m`.
Over ℝ the phase is a sign; over ℂ, division by a positive number preserves the principal argument.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace MagnitudeHalfShift
open OSR.Toolkit.MagnitudeHalfShift

def firstAffine := add (v "d") (mul (v "e") (v "x"))
def secondAffine := add (v "f") (mul (v "g") (v "x"))
def quadratic := add (add (v "a") (mul (v "b") (v "x"))) (mul (v "c") (.pow (v "x") (i 2)))

def source (rootOnQuadratic : Bool) : CalculusRule :=
  if rootOnQuadratic then rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting
  else rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting

def integrand (rootOnQuadratic : Bool) : Expr :=
  if rootOnQuadratic then shifted secondAffine (v "n") (sqrt quadratic) firstAffine
  else shifted firstAffine (v "m") (sqrt secondAffine) quadratic

def rewrite (rootOnQuadratic : Bool) : CalculusRule := { source rootOnQuadratic with
  conditions := []
  integrals := [("I1", integrand rootOnQuadratic)] }

private theorem rewrite_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : HalfShiftLaw I P) (wantQuadratic : Bool) :
    ReductionHoldsForAllExponents I P "x" (rewrite wantQuadratic).conditions (rewrite wantQuadratic).body
      (rewrite wantQuadratic).result (rewrite wantQuadratic).integrals := by
  cases wantQuadratic
  · refine L.same_integral (by decide) fun env _ x hF => ?_
    simp only [rewrite, source, ite_false, Bool.false_eq_true,
      rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting,
      integrand, shifted, firstAffine, secondAffine, quadratic] at hF ⊢
    read_rule at hF ⊢
    obtain ⟨hA, hB, hden⟩ := hF
    obtain ⟨ha, ha0, hr, hw, hp, he⟩ := S _ _ hA
    have hs := L.root_ne_zero hr ha0
    have hb0 : I.root (env "f" + env "g" * x) 2 ≠ 0 := fun h => hden (by rw [h, zero_mul])
    have hc0 : env "a" + env "b" * x + env "c" * x ^ 2 ≠ 0 := fun h => hden (by rw [h, mul_zero])
    exact ⟨⟨⟨⟨⟨ha, hr⟩, hB⟩, mul_ne_zero hs hb0⟩,
      ⟨⟨⟨ha, ha0⟩, hw⟩, ⟨ha, hp⟩, hc0⟩⟩, combine hs he⟩
  · refine L.same_integral (by decide) fun env _ x hF => ?_
    simp only [rewrite, source, ite_true,
      rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting,
      integrand, shifted, firstAffine, secondAffine, quadratic] at hF ⊢
    read_rule at hF ⊢
    obtain ⟨hA, hB, hden⟩ := hF
    obtain ⟨ha, ha0, hr, hw, hp, he⟩ := S _ _ hA
    have hs := L.root_ne_zero hr ha0
    have hb0 : I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2 ≠ 0 :=
      fun h => hden (by rw [h, mul_zero])
    have hc0 : env "d" + env "e" * x ≠ 0 := fun h => hden (by rw [h, zero_mul])
    refine ⟨⟨⟨⟨⟨ha, hr⟩, hB⟩, mul_ne_zero hs hb0⟩,
      ⟨⟨⟨ha, ha0⟩, hw⟩, ⟨ha, hp⟩, hc0⟩⟩, ?_⟩
    rw [mul_comm (env "d" + env "e" * x) (I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2)]
    exact combine hs he

end MagnitudeHalfShift

open OSR.Toolkit.MagnitudeHalfShift

/-- Shift the half power of the magnitude, keeping the sign or phase power in the integrand. -/
def rubi01_02_01_03Rule024HalfShiftWithMagnitude : CalculusRule where
  id := "integration.rubi01_02_01_03Rule024HalfShiftWithMagnitude"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:100"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.body
  result := .var "I1"
  integrals := [("I1", MagnitudeHalfShift.integrand false)]
  independent := rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.independent
  conditions := []
  priority := rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.priority
  description := "RUBI 1.2.1.3 #100: half shift with the magnitude of the affine base"
  provenance := rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.provenance

theorem rubi01_02_01_03Rule024HalfShiftWithMagnitude_holds_real :
    rubi01_02_01_03Rule024HalfShiftWithMagnitude.HoldsForAllExponents .real :=
  MagnitudeHalfShift.rewrite_holds InterpretationLaws.real OSR.Toolkit.MagnitudeHalfShift.half_shift_real false

example :
    let env : String → ℝ := fun k => if k = "d" then -1 else if k = "f" ∨ k = "a" ∨ k = "m" then 1 else 0
    TermIsDefined .real .real env rubi01_02_01_03Rule024HalfShiftWithMagnitude.body := by
  norm_num [rubi01_02_01_03Rule024HalfShiftWithMagnitude, rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.cpow_def, intValue?_eq_some_iff, ComplexFunctions.sqrt]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_01_03Rule024HalfShiftWithMagnitude_holds_complex :
    rubi01_02_01_03Rule024HalfShiftWithMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  MagnitudeHalfShift.rewrite_holds InterpretationLaws.complex OSR.Toolkit.MagnitudeHalfShift.half_shift_complex false

example :
    let env : String → ℂ := fun k => if k = "d" then -1 else if k = "f" ∨ k = "a" ∨ k = "m" then 1 else 0
    TermIsDefined .complex .complex env rubi01_02_01_03Rule024HalfShiftWithMagnitude.body := by
  norm_num [rubi01_02_01_03Rule024HalfShiftWithMagnitude, rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.cpow_def, intValue?_eq_some_iff, ComplexFunctions.sqrt]
  exact ⟨1, by norm_num⟩


/-- Shift the half power of the magnitude, keeping the sign or phase power in the integrand. -/
def rubi01_02_01_03Rule112HalfShiftWithMagnitude : CalculusRule where
  id := "integration.rubi01_02_01_03Rule112HalfShiftWithMagnitude"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:173"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.body
  result := .var "I1"
  integrals := [("I1", MagnitudeHalfShift.integrand true)]
  independent := rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.independent
  conditions := []
  priority := rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.priority
  description := "RUBI 1.2.1.3 #173: half shift with the magnitude of the affine base"
  provenance := rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.provenance

theorem rubi01_02_01_03Rule112HalfShiftWithMagnitude_holds_real :
    rubi01_02_01_03Rule112HalfShiftWithMagnitude.HoldsForAllExponents .real :=
  MagnitudeHalfShift.rewrite_holds InterpretationLaws.real OSR.Toolkit.MagnitudeHalfShift.half_shift_real true

example :
    let env : String → ℝ := fun k => if k = "f" then -1 else if k = "d" ∨ k = "a" ∨ k = "n" then 1 else 0
    TermIsDefined .real .real env rubi01_02_01_03Rule112HalfShiftWithMagnitude.body := by
  norm_num [rubi01_02_01_03Rule112HalfShiftWithMagnitude, rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.cpow_def, intValue?_eq_some_iff, ComplexFunctions.sqrt]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_01_03Rule112HalfShiftWithMagnitude_holds_complex :
    rubi01_02_01_03Rule112HalfShiftWithMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  MagnitudeHalfShift.rewrite_holds InterpretationLaws.complex OSR.Toolkit.MagnitudeHalfShift.half_shift_complex true

example :
    let env : String → ℂ := fun k => if k = "f" then -1 else if k = "d" ∨ k = "a" ∨ k = "n" then 1 else 0
    TermIsDefined .complex .complex env rubi01_02_01_03Rule112HalfShiftWithMagnitude.body := by
  norm_num [rubi01_02_01_03Rule112HalfShiftWithMagnitude, rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.cpow_def, intValue?_eq_some_iff, ComplexFunctions.sqrt]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
