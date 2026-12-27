module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules007To078
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctangentCoordinate
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.BranchCutSubstitution
import OSR.Toolkit.InverseSecantSubstitution

@[expose] public section

/-! # Keep the original powers in the arctangent coordinate -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

namespace ExponentialAngleCoordinate
abbrev slopeKey : String := "a"
abbrev weight := Expr.app1 .exp (mul (v "n") (v "x"))
abbrev binomial (t : Expr) := Expr.pow (base "c" "d" (sqExpr t)) (v "p")
abbrev coordinate (recip : Bool) := Expr.app1 (if recip then .cot else .tan) (v "x")
abbrev originalX (recip : Bool) := mul (coordinate recip) (inv (v slopeKey))
abbrev transform (recip : Bool) := mul (add (.int 1) (sqExpr (coordinate recip)))
  (mul (mul (.pow (originalX recip) (v "m")) (binomial (originalX recip))) weight)

end ExponentialAngleCoordinate
open ExponentialAngleCoordinate

/-- Substitute the coordinate into the original bases before evaluating the powers. -/
def rubi05_03_06Rule064SubstituteBeforeTakingPowers : CalculusRule where
  id := "integration.rubi05_03_06Rule064SubstituteBeforeTakingPowers"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:62"
  shape := .antiderivSubst; x := "x"
  body := rubi05_03_06Rule064XPowerTimesQuadraticBinomialPowerTimesExpOfArccotSubstitution.body
  result := mul (mul (.int (-1)) (inv (v slopeKey))) (v "I1")
  integrals := [("I1", transform true)]
  substs := rubi05_03_06Rule064XPowerTimesQuadraticBinomialPowerTimesExpOfArccotSubstitution.substs
  offCutComplex := rubi05_03_06Rule064XPowerTimesQuadraticBinomialPowerTimesExpOfArccotSubstitution.offCutComplex
  independent := rubi05_03_06Rule064XPowerTimesQuadraticBinomialPowerTimesExpOfArccotSubstitution.independent
  conditions := []
  priority := rubi05_03_06Rule064XPowerTimesQuadraticBinomialPowerTimesExpOfArccotSubstitution.priority
  description := "RUBI 5.3.6 #62: substitute inside the original powers"
  provenance := rubi05_03_06Rule064XPowerTimesQuadraticBinomialPowerTimesExpOfArccotSubstitution.provenance

private theorem rubi05_03_06Rule064SubstituteBeforeTakingPowers_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (V : CosSinOfArctanLaws I)
    (O : NonzeroDerivativeMapsAreOpen 𝕜) : let r := rubi05_03_06Rule064SubstituteBeforeTakingPowers
    SubstitutionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals r.substs := by
  refine L.substitution_open_map_near O fun env hc => ?_
  simp only [rubi05_03_06Rule064SubstituteBeforeTakingPowers, rubi05_03_06Rule064XPowerTimesQuadraticBinomialPowerTimesExpOfArccotSubstitution, transform, weight, binomial, originalX, coordinate, slopeKey,
    base, sqExpr, add, mul, inv, v, ite_true, ite_false, Bool.false_eq_true] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun t => I.arctan ((env "a" * t)⁻¹), fun t => (1 + ((env "a" * t)⁻¹)^2)⁻¹ * (-env "a" / (env "a" * t)^2),
    fun _ => -1 * (env "a")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht _ => ?_⟩
  have hA : I.arctanDefined ((env "a" * t)⁻¹) := by tauto
  have harg : env "a" * t ≠ 0 := by tauto
  have hscale := left_ne_zero_of_mul harg
  obtain ⟨hd, hd0, hdef, hval, hJ⟩ := ArctangentCoordinate.reciprocal L V harg hA
  have hx : (env "a" * t) * (env "a")⁻¹ = t := by field_simp
  refine ⟨hd, hd0, hasDerivAt_const _ _, ?_⟩
  simp only [hval, hx]
  refine ⟨by tauto, ?_, ?_, by simp [hscale]⟩
  · tauto
  · linear_combination -(P.pow t (env "m") * P.pow (env "c" + env "d" * t ^ 2) (env "p") *
      I.exp (env "n" * I.arctan (env "a" * t)⁻¹)) * hJ

/-- This substitution uses no registered heads. -/
def rubi05_03_06Rule064SubstituteBeforeTakingPowers.heads : List HeadSemantics := []

theorem rubi05_03_06Rule064SubstituteBeforeTakingPowers_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_06Rule064SubstituteBeforeTakingPowers.heads rubi05_03_06Rule064SubstituteBeforeTakingPowers .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule064SubstituteBeforeTakingPowers.heads], fun E _ =>
    rubi05_03_06Rule064SubstituteBeforeTakingPowers_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_03_06Rule064SubstituteBeforeTakingPowers_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_06Rule064SubstituteBeforeTakingPowers.heads rubi05_03_06Rule064SubstituteBeforeTakingPowers .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule064SubstituteBeforeTakingPowers.heads])
    (fun _ _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_06Rule064SubstituteBeforeTakingPowers_holds_of_laws (.complex_away_from_log_cut E) (.complex_away_from_log_cut E)
        nonzeroDerivativeMapsAreOpen_complex

example :
    let env : String → ℝ := fun k => if k = "m" then 1/2 else if k = "p" then 1/3 else if k = "a" then -2 else if k = "c" then 2 else if k = "d" then 3 else if k = "x" ∨ k = "a" then 1 else 0
    AllConditionsHold .real .real env rubi05_03_06Rule064SubstituteBeforeTakingPowers.conditions ∧
    TermIsDefined .real .real env rubi05_03_06Rule064SubstituteBeforeTakingPowers.body := by
  norm_num [rubi05_03_06Rule064SubstituteBeforeTakingPowers, rubi05_03_06Rule064XPowerTimesQuadraticBinomialPowerTimesExpOfArccotSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real,
    Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]

example :
    let env : String → ℂ := fun k => if k = "m" then 1/2 else if k = "p" then 1/3 else if k = "a" then -2 else if k = "c" then 2 else if k = "d" then 3 else if k = "x" ∨ k = "a" then 1 else 0
    AllConditionsHold .complex .complex env rubi05_03_06Rule064SubstituteBeforeTakingPowers.conditions ∧
    TermIsDefined .complex .complex env rubi05_03_06Rule064SubstituteBeforeTakingPowers.body := by
  norm_num [rubi05_03_06Rule064SubstituteBeforeTakingPowers, rubi05_03_06Rule064XPowerTimesQuadraticBinomialPowerTimesExpOfArccotSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex,
    Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]

end OSR.Rubi
