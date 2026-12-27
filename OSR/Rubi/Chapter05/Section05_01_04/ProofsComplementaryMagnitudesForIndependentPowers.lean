module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules039To060OfXPowerOverSqrtQuadraticBinomialAndGeneralForms
public import OSR.Toolkit.IndependentMagnitudeProduct
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Combine independent powers on the magnitude of a complementary product -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer
open OSR.Toolkit.IndependentMagnitudeProduct

namespace WeightedInverseComplement
abbrev qnorm := mul (mul (v "d") (v "f"))
  (add (.int 1) (mul (.int (-1)) (sqExpr (mul (v "c") (v "x")))))
abbrev rest := monomial "h" "m"
abbrev angleWeight (cosine : Bool) := Expr.pow
  (base "a" "b" (.app1 (if cosine then .arccos else .arcsin) (mul (v "c") (v "x")))) (v "n")
abbrev combined := redistributed (base "d" "e" (v "x")) (base "f" "g" (v "x")) qnorm (v "p") (v "q")
end WeightedInverseComplement
open WeightedInverseComplement

/-- Combine the shared magnitude power and keep both phase powers. -/
def rubi05_01_04Rule059CombineIndependentMagnitudes : CalculusRule where
  id := "integration.rubi05_01_04Rule059CombineIndependentMagnitudes"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:51"
  shape := .antiderivRec; x := "x"
  body := rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting.body
  result := .var "I1"
  integrals := [("I1", mul (mul rest combined) (angleWeight false))]
  independent := rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting.independent
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.pow (.var "c") (.int 2)) (.app2 .mul (.var "d") (.var "f")))) (.int 0)]
  priority := rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting.priority
  description := "RUBI 5.1.4 #51: combine the common magnitude power"
  provenance := rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting.provenance

private theorem rubi05_01_04Rule059CombineIndependentMagnitudes_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P)
    : let r := rubi05_01_04Rule059CombineIndependentMagnitudes
      ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_04Rule059CombineIndependentMagnitudes, rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting, redistributed, qnorm, combined, rest, angleWeight, monomial, base, phase, magnitude, sqExpr,
    ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨⟨hW, hU⟩, hV⟩, hT⟩ := hF
  have hEq : env "d" * env "f" * (1 + -1 * (env "c" * x) ^ 2) =
      (env "d" + env "e" * x) * (env "f" + env "g" * x) := by
    linear_combination -x * hc.1 - x ^ 2 * hc.2
  obtain ⟨hu0, hv0, hu, hv, hd, hz, he⟩ := redistribute_values L S hEq hU hV
  simp only [Bool.false_and, Bool.false_eq_true, false_and, false_or]
  refine ⟨⟨⟨hW, ⟨⟨⟨S.absDefined _, hu0⟩, hu⟩, ⟨S.absDefined _, hv0⟩, hv⟩,
    ⟨S.absDefined _, hd⟩, S.absDefined _, hz⟩, hT⟩, ?_⟩
  rw [he]
  ring

theorem rubi05_01_04Rule059CombineIndependentMagnitudes_holds_real : rubi05_01_04Rule059CombineIndependentMagnitudes.HoldsForAllExponents .real :=
  rubi05_01_04Rule059CombineIndependentMagnitudes_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "g" then -1 else if k = "x" then 1/2 else if k = "p" then 1/3 else if k = "q" then 1/5 else if k = "d" ∨ k = "e" ∨ k = "f" ∨ k = "a" ∨ k = "h" ∨ k = "c" then 1 else 0
    AllConditionsHold .real .real env rubi05_01_04Rule059CombineIndependentMagnitudes.conditions ∧
    TermIsDefined .real .real env rubi05_01_04Rule059CombineIndependentMagnitudes.body := by
  norm_num [rubi05_01_04Rule059CombineIndependentMagnitudes, rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi05_01_04Rule059CombineIndependentMagnitudes_holds_complex : rubi05_01_04Rule059CombineIndependentMagnitudes.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_04Rule059CombineIndependentMagnitudes_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "g" then -1 else if k = "x" then 1/2 else if k = "p" then 1/3 else if k = "q" then 1/5 else if k = "d" ∨ k = "e" ∨ k = "f" ∨ k = "a" ∨ k = "h" ∨ k = "c" then 1 else 0
    AllConditionsHold .complex .complex env rubi05_01_04Rule059CombineIndependentMagnitudes.conditions ∧
    TermIsDefined .complex .complex env rubi05_01_04Rule059CombineIndependentMagnitudes.body := by
  norm_num [rubi05_01_04Rule059CombineIndependentMagnitudes, rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]


/-- Combine the shared magnitude power and keep both phase powers. -/
def rubi05_01_04Rule060CombineIndependentMagnitudes : CalculusRule where
  id := "integration.rubi05_01_04Rule060CombineIndependentMagnitudes"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:52"
  shape := .antiderivRec; x := "x"
  body := rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting.body
  result := .var "I1"
  integrals := [("I1", mul (mul rest combined) (angleWeight true))]
  independent := rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting.independent
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.pow (.var "c") (.int 2)) (.app2 .mul (.var "d") (.var "f")))) (.int 0)]
  priority := rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting.priority
  description := "RUBI 5.1.4 #52: combine the common magnitude power"
  provenance := rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting.provenance

private theorem rubi05_01_04Rule060CombineIndependentMagnitudes_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P)
    : let r := rubi05_01_04Rule060CombineIndependentMagnitudes
      ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_04Rule060CombineIndependentMagnitudes, rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting, redistributed, qnorm, combined, rest, angleWeight, monomial, base, phase, magnitude, sqExpr,
    ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨⟨hW, hU⟩, hV⟩, hT⟩ := hF
  have hEq : env "d" * env "f" * (1 + -1 * (env "c" * x) ^ 2) =
      (env "d" + env "e" * x) * (env "f" + env "g" * x) := by
    linear_combination -x * hc.1 - x ^ 2 * hc.2
  obtain ⟨hu0, hv0, hu, hv, hd, hz, he⟩ := redistribute_values L S hEq hU hV
  simp only [Bool.false_and, Bool.false_eq_true, false_and, false_or]
  refine ⟨⟨⟨hW, ⟨⟨⟨S.absDefined _, hu0⟩, hu⟩, ⟨S.absDefined _, hv0⟩, hv⟩,
    ⟨S.absDefined _, hd⟩, S.absDefined _, hz⟩, hT⟩, ?_⟩
  rw [he]
  ring

theorem rubi05_01_04Rule060CombineIndependentMagnitudes_holds_real : rubi05_01_04Rule060CombineIndependentMagnitudes.HoldsForAllExponents .real :=
  rubi05_01_04Rule060CombineIndependentMagnitudes_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "g" then -1 else if k = "x" then 1/2 else if k = "p" then 1/3 else if k = "q" then 1/5 else if k = "d" ∨ k = "e" ∨ k = "f" ∨ k = "a" ∨ k = "h" ∨ k = "c" then 1 else 0
    AllConditionsHold .real .real env rubi05_01_04Rule060CombineIndependentMagnitudes.conditions ∧
    TermIsDefined .real .real env rubi05_01_04Rule060CombineIndependentMagnitudes.body := by
  norm_num [rubi05_01_04Rule060CombineIndependentMagnitudes, rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi05_01_04Rule060CombineIndependentMagnitudes_holds_complex : rubi05_01_04Rule060CombineIndependentMagnitudes.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_04Rule060CombineIndependentMagnitudes_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "g" then -1 else if k = "x" then 1/2 else if k = "p" then 1/3 else if k = "q" then 1/5 else if k = "d" ∨ k = "e" ∨ k = "f" ∨ k = "a" ∨ k = "h" ∨ k = "c" then 1 else 0
    AllConditionsHold .complex .complex env rubi05_01_04Rule060CombineIndependentMagnitudes.conditions ∧
    TermIsDefined .complex .complex env rubi05_01_04Rule060CombineIndependentMagnitudes.body := by
  norm_num [rubi05_01_04Rule060CombineIndependentMagnitudes, rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
