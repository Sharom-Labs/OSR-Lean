module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules003To104
public import OSR.Toolkit.IndependentMagnitudeProduct
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Combine independent powers on the magnitude of a complementary product -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer
open OSR.Toolkit.IndependentMagnitudeProduct

namespace TrigComplementMagnitudes
abbrev angle := base "e" "f" (v "x")
abbrev wave (cosine : Bool) := Expr.app1 (if cosine then .cos else .sin) angle
abbrev qnorm (cosine : Bool) := mul (mul (v "a") (v "c")) (sqExpr (wave (!cosine)))
abbrev rest := Expr.pow (base "g" "h" (v "x")) (v "p")
abbrev combined (cosine : Bool) := redistributed (base "c" "d" (wave cosine))
  (base "a" "b" (wave cosine)) (qnorm cosine) (v "n") (v "m")
end TrigComplementMagnitudes
open TrigComplementMagnitudes

/-- Combine the shared magnitude power and keep both phase powers. -/
def rubi04_07_09Rule090CombineIndependentMagnitudes : CalculusRule where
  id := "integration.rubi04_07_09Rule090CombineIndependentMagnitudes"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:88"
  shape := .antiderivRec; x := "x"
  body := rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting.body
  result := .var "I1"
  integrals := [("I1", mul rest (combined false))]
  independent := rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting.independent
  conditions := [.or (.eq (.var "f") (.int 0)) (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)),
    .or (.eq (.var "f") (.int 0)) (.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.var "b") (.var "d"))) (.int 0)),
    .or (.ne (.var "f") (.int 0)) (.eq (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.app1 .cos (.var "e")) (.int 2))) (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.var "e")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.var "e"))))))]
  priority := rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting.priority
  description := "RUBI 4.7.9 #88: combine the common magnitude power"
  provenance := rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting.provenance

private theorem rubi04_07_09Rule090CombineIndependentMagnitudes_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P)
    (circle : ∀ t, I.sin t ^ 2 + I.cos t ^ 2 = 1)
    : let r := rubi04_07_09Rule090CombineIndependentMagnitudes
      ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule090CombineIndependentMagnitudes, rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting, redistributed, qnorm, combined, rest, wave, angle, base, phase, magnitude, sqExpr,
    ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨hW, hV⟩, hU⟩ := hF
  let a := env "e" + env "f" * x
  have hEq : env "a" * env "c" * I.cos a ^ 2 =
      (env "c" + env "d" * I.sin a) * (env "a" + env "b" * I.sin a) := by
    by_cases hf : env "f" = 0
    · simpa [a, hf] using hc.2.2.resolve_left (not_not_intro hf)
    · linear_combination env "a" * env "c" * circle a - I.sin a * hc.1.resolve_left hf -
        I.sin a ^ 2 * hc.2.1.resolve_left hf
  obtain ⟨hu0, hv0, hu, hv, hd, hz, he⟩ := redistribute_values L S hEq hU hV
  simp only [Bool.false_and, Bool.false_eq_true, false_and, false_or]
  refine ⟨⟨hW, ⟨⟨⟨S.absDefined _, hu0⟩, hu⟩, ⟨S.absDefined _, hv0⟩, hv⟩,
    ⟨S.absDefined _, hd⟩, S.absDefined _, hz⟩, ?_⟩
  rw [he]
  ring

theorem rubi04_07_09Rule090CombineIndependentMagnitudes_holds_real : rubi04_07_09Rule090CombineIndependentMagnitudes.HoldsForAllExponents .real :=
  rubi04_07_09Rule090CombineIndependentMagnitudes_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real (fun t => Real.sin_sq_add_cos_sq t)

example :
    let env : String → ℝ := fun k => if k = "d" then -1 else if k = "p" ∨ k = "n" then 1/2 else if k = "m" then 1/3 else if k = "b" then 1 else if k = "a" ∨ k = "c" ∨ k = "g" then 1 else 0
    AllConditionsHold .real .real env rubi04_07_09Rule090CombineIndependentMagnitudes.conditions ∧
    TermIsDefined .real .real env rubi04_07_09Rule090CombineIndependentMagnitudes.body := by
  norm_num [rubi04_07_09Rule090CombineIndependentMagnitudes, rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting, base, sqExpr, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi04_07_09Rule090CombineIndependentMagnitudes_holds_complex : rubi04_07_09Rule090CombineIndependentMagnitudes.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule090CombineIndependentMagnitudes_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex (fun t => Complex.sin_sq_add_cos_sq t)

example :
    let env : String → ℂ := fun k => if k = "d" then -1 else if k = "p" ∨ k = "n" then 1/2 else if k = "m" then 1/3 else if k = "b" then 1 else if k = "a" ∨ k = "c" ∨ k = "g" then 1 else 0
    AllConditionsHold .complex .complex env rubi04_07_09Rule090CombineIndependentMagnitudes.conditions ∧
    TermIsDefined .complex .complex env rubi04_07_09Rule090CombineIndependentMagnitudes.body := by
  norm_num [rubi04_07_09Rule090CombineIndependentMagnitudes, rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting, base, sqExpr, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]


/-- Combine the shared magnitude power and keep both phase powers. -/
def rubi04_07_09Rule091CombineIndependentMagnitudes : CalculusRule where
  id := "integration.rubi04_07_09Rule091CombineIndependentMagnitudes"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:89"
  shape := .antiderivRec; x := "x"
  body := rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting.body
  result := .var "I1"
  integrals := [("I1", mul rest (combined true))]
  independent := rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting.independent
  conditions := [.or (.eq (.var "f") (.int 0)) (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)),
    .or (.eq (.var "f") (.int 0)) (.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.var "b") (.var "d"))) (.int 0)),
    .or (.ne (.var "f") (.int 0)) (.eq (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.app1 .sin (.var "e")) (.int 2))) (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cos (.var "e")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.var "e"))))))]
  priority := rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting.priority
  description := "RUBI 4.7.9 #89: combine the common magnitude power"
  provenance := rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting.provenance

private theorem rubi04_07_09Rule091CombineIndependentMagnitudes_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P)
    (circle : ∀ t, I.sin t ^ 2 + I.cos t ^ 2 = 1)
    : let r := rubi04_07_09Rule091CombineIndependentMagnitudes
      ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule091CombineIndependentMagnitudes, rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting, redistributed, qnorm, combined, rest, wave, angle, base, phase, magnitude, sqExpr,
    ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨hW, hV⟩, hU⟩ := hF
  let a := env "e" + env "f" * x
  have hEq : env "a" * env "c" * I.sin a ^ 2 =
      (env "c" + env "d" * I.cos a) * (env "a" + env "b" * I.cos a) := by
    by_cases hf : env "f" = 0
    · simpa [a, hf] using hc.2.2.resolve_left (not_not_intro hf)
    · linear_combination env "a" * env "c" * circle a - I.cos a * hc.1.resolve_left hf -
        I.cos a ^ 2 * hc.2.1.resolve_left hf
  obtain ⟨hu0, hv0, hu, hv, hd, hz, he⟩ := redistribute_values L S hEq hU hV
  simp only [Bool.false_and, Bool.false_eq_true, false_and, false_or]
  refine ⟨⟨hW, ⟨⟨⟨S.absDefined _, hu0⟩, hu⟩, ⟨S.absDefined _, hv0⟩, hv⟩,
    ⟨S.absDefined _, hd⟩, S.absDefined _, hz⟩, ?_⟩
  rw [he]
  ring

theorem rubi04_07_09Rule091CombineIndependentMagnitudes_holds_real : rubi04_07_09Rule091CombineIndependentMagnitudes.HoldsForAllExponents .real :=
  rubi04_07_09Rule091CombineIndependentMagnitudes_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real (fun t => Real.sin_sq_add_cos_sq t)

example :
    let env : String → ℝ := fun k => if k = "e" then (Real.pi) / 2 else if k = "d" then -1 else if k = "p" ∨ k = "n" then 1/2 else if k = "m" then 1/3 else if k = "b" then 1 else if k = "a" ∨ k = "c" ∨ k = "g" then 1 else 0
    AllConditionsHold .real .real env rubi04_07_09Rule091CombineIndependentMagnitudes.conditions ∧
    TermIsDefined .real .real env rubi04_07_09Rule091CombineIndependentMagnitudes.body := by
  norm_num [rubi04_07_09Rule091CombineIndependentMagnitudes, rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting, base, sqExpr, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.ofReal_div, Real.cos_pi_div_two]

theorem rubi04_07_09Rule091CombineIndependentMagnitudes_holds_complex : rubi04_07_09Rule091CombineIndependentMagnitudes.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule091CombineIndependentMagnitudes_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex (fun t => Complex.sin_sq_add_cos_sq t)

example :
    let env : String → ℂ := fun k => if k = "e" then ((Real.pi : ℂ)) / 2 else if k = "d" then -1 else if k = "p" ∨ k = "n" then 1/2 else if k = "m" then 1/3 else if k = "b" then 1 else if k = "a" ∨ k = "c" ∨ k = "g" then 1 else 0
    AllConditionsHold .complex .complex env rubi04_07_09Rule091CombineIndependentMagnitudes.conditions ∧
    TermIsDefined .complex .complex env rubi04_07_09Rule091CombineIndependentMagnitudes.body := by
  norm_num [rubi04_07_09Rule091CombineIndependentMagnitudes, rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting, base, sqExpr, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.ofReal_div, Real.cos_pi_div_two]

end OSR.Rubi
