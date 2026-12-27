module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules105To120WithPowersOfXAndQuadraticBinomial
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

namespace WeightedAngleCoordinate
abbrev slopeKey : String := "c"
abbrev weight := Expr.pow (base "a" "b" (v "x")) (v "p")
abbrev binomial (t : Expr) := Expr.pow (base "d" "e" (sqExpr t)) (v "q")
abbrev coordinate (recip : Bool) := Expr.app1 (if recip then .cot else .tan) (v "x")
abbrev originalX (recip : Bool) := mul (coordinate recip) (inv (v slopeKey))
abbrev transform (recip : Bool) := mul (add (.int 1) (sqExpr (coordinate recip)))
  (mul (mul (.pow (originalX recip) (v "m")) (binomial (originalX recip))) weight)

end WeightedAngleCoordinate
open WeightedAngleCoordinate

/-- Substitute the coordinate into the original bases before evaluating the powers. -/
def rubi05_03_04Rule107SubstituteBeforeTakingPowers : CalculusRule where
  id := "integration.rubi05_03_04Rule107SubstituteBeforeTakingPowers"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:99"
  shape := .antiderivSubst; x := "x"
  body := rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution.body
  result := mul ((inv (v slopeKey))) (v "I1")
  integrals := [("I1", transform false)]
  substs := rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution.substs
  offCutComplex := rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution.offCutComplex
  independent := rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution.independent
  conditions := [.ne (.var "c") (.int 0)]
  priority := rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution.priority
  description := "RUBI 5.3.4 #99: substitute inside the original powers"
  provenance := rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution.provenance

private theorem rubi05_03_04Rule107SubstituteBeforeTakingPowers_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (V : CosSinOfArctanLaws I)
    (O : NonzeroDerivativeMapsAreOpen 𝕜) : let r := rubi05_03_04Rule107SubstituteBeforeTakingPowers
    SubstitutionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals r.substs := by
  refine L.substitution_open_map_near O fun env hc => ?_
  simp only [rubi05_03_04Rule107SubstituteBeforeTakingPowers, rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution, transform, weight, binomial, originalX, coordinate, slopeKey,
    base, sqExpr, add, mul, inv, v, ite_true, ite_false, Bool.false_eq_true] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun t => I.arctan ((env "c" * t)), fun t => (1 + (env "c" * t)^2)⁻¹ * env "c",
    fun _ => (env "c")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht _ => ?_⟩
  have hA : I.arctanDefined ((env "c" * t)) := by tauto
  have hscale := hc
  obtain ⟨hd, hd0, hdef, hval, hJ⟩ := ArctangentCoordinate.direct L V hscale hA
  have hx : (env "c" * t) * (env "c")⁻¹ = t := by field_simp
  refine ⟨hd, hd0, hasDerivAt_const _ _, ?_⟩
  simp only [hval, hx]
  refine ⟨by tauto, ?_, ?_, by simp [hscale]⟩
  · tauto
  · linear_combination -(P.pow t (env "m") * P.pow (env "d" + env "e" * t ^ 2) (env "q") *
      P.pow (env "a" + env "b" * I.arctan (env "c" * t)) (env "p")) * hJ

/-- This substitution uses no registered heads. -/
def rubi05_03_04Rule107SubstituteBeforeTakingPowers.heads : List HeadSemantics := []

theorem rubi05_03_04Rule107SubstituteBeforeTakingPowers_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_04Rule107SubstituteBeforeTakingPowers.heads rubi05_03_04Rule107SubstituteBeforeTakingPowers .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule107SubstituteBeforeTakingPowers.heads], fun E _ =>
    rubi05_03_04Rule107SubstituteBeforeTakingPowers_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_03_04Rule107SubstituteBeforeTakingPowers_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_04Rule107SubstituteBeforeTakingPowers.heads rubi05_03_04Rule107SubstituteBeforeTakingPowers .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule107SubstituteBeforeTakingPowers.heads])
    (fun _ _ => branchCutsAreThin_arctan (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule107SubstituteBeforeTakingPowers_holds_of_laws (.complex_away_from_log_cut E) (.complex_away_from_log_cut E)
        nonzeroDerivativeMapsAreOpen_complex

/-- Substitute the coordinate into the original bases before evaluating the powers. -/
def rubi05_03_04Rule109SubstituteBeforeTakingPowers : CalculusRule where
  id := "integration.rubi05_03_04Rule109SubstituteBeforeTakingPowers"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:101"
  shape := .antiderivSubst; x := "x"
  body := rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.body
  result := mul (mul (.int (-1)) (inv (v slopeKey))) (v "I1")
  integrals := [("I1", transform true)]
  substs := rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.substs
  offCutComplex := rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.offCutComplex
  independent := rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.independent
  conditions := []
  priority := rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.priority
  description := "RUBI 5.3.4 #101: substitute inside the original powers"
  provenance := rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.provenance

private theorem rubi05_03_04Rule109SubstituteBeforeTakingPowers_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (V : CosSinOfArctanLaws I)
    (O : NonzeroDerivativeMapsAreOpen 𝕜) : let r := rubi05_03_04Rule109SubstituteBeforeTakingPowers
    SubstitutionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals r.substs := by
  refine L.substitution_open_map_near O fun env hc => ?_
  simp only [rubi05_03_04Rule109SubstituteBeforeTakingPowers, rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution, transform, weight, binomial, originalX, coordinate, slopeKey,
    base, sqExpr, add, mul, inv, v, ite_true, ite_false, Bool.false_eq_true] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun t => I.arctan ((env "c" * t)⁻¹), fun t => (1 + ((env "c" * t)⁻¹)^2)⁻¹ * (-env "c" / (env "c" * t)^2),
    fun _ => -1 * (env "c")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht _ => ?_⟩
  have hA : I.arctanDefined ((env "c" * t)⁻¹) := by tauto
  have harg : env "c" * t ≠ 0 := by tauto
  have hscale := left_ne_zero_of_mul harg
  obtain ⟨hd, hd0, hdef, hval, hJ⟩ := ArctangentCoordinate.reciprocal L V harg hA
  have hx : (env "c" * t) * (env "c")⁻¹ = t := by field_simp
  refine ⟨hd, hd0, hasDerivAt_const _ _, ?_⟩
  simp only [hval, hx]
  refine ⟨by tauto, ?_, ?_, by simp [hscale]⟩
  · tauto
  · linear_combination -(P.pow t (env "m") * P.pow (env "d" + env "e" * t ^ 2) (env "q") *
      P.pow (env "a" + env "b" * I.arctan (env "c" * t)⁻¹) (env "p")) * hJ

/-- This substitution uses no registered heads. -/
def rubi05_03_04Rule109SubstituteBeforeTakingPowers.heads : List HeadSemantics := []

theorem rubi05_03_04Rule109SubstituteBeforeTakingPowers_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_04Rule109SubstituteBeforeTakingPowers.heads rubi05_03_04Rule109SubstituteBeforeTakingPowers .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule109SubstituteBeforeTakingPowers.heads], fun E _ =>
    rubi05_03_04Rule109SubstituteBeforeTakingPowers_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_03_04Rule109SubstituteBeforeTakingPowers_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_04Rule109SubstituteBeforeTakingPowers.heads rubi05_03_04Rule109SubstituteBeforeTakingPowers .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule109SubstituteBeforeTakingPowers.heads])
    (fun _ _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule109SubstituteBeforeTakingPowers_holds_of_laws (.complex_away_from_log_cut E) (.complex_away_from_log_cut E)
        nonzeroDerivativeMapsAreOpen_complex

/-- Substitute the coordinate into the original bases before evaluating the powers. -/
def rubi05_03_04Rule110SubstituteBeforeTakingPowers : CalculusRule where
  id := "integration.rubi05_03_04Rule110SubstituteBeforeTakingPowers"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:102"
  shape := .antiderivSubst; x := "x"
  body := rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.body
  result := mul (mul (.int (-1)) (inv (v slopeKey))) (v "I1")
  integrals := [("I1", transform true)]
  substs := rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.substs
  offCutComplex := rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.offCutComplex
  independent := rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.independent
  conditions := []
  priority := rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.priority
  description := "RUBI 5.3.4 #102: substitute inside the original powers"
  provenance := rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.provenance

private theorem rubi05_03_04Rule110SubstituteBeforeTakingPowers_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (V : CosSinOfArctanLaws I)
    (O : NonzeroDerivativeMapsAreOpen 𝕜) : let r := rubi05_03_04Rule110SubstituteBeforeTakingPowers
    SubstitutionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals r.substs := by
  refine L.substitution_open_map_near O fun env hc => ?_
  simp only [rubi05_03_04Rule110SubstituteBeforeTakingPowers, rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution, transform, weight, binomial, originalX, coordinate, slopeKey,
    base, sqExpr, add, mul, inv, v, ite_true, ite_false, Bool.false_eq_true] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun t => I.arctan ((env "c" * t)⁻¹), fun t => (1 + ((env "c" * t)⁻¹)^2)⁻¹ * (-env "c" / (env "c" * t)^2),
    fun _ => -1 * (env "c")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht _ => ?_⟩
  have hA : I.arctanDefined ((env "c" * t)⁻¹) := by tauto
  have harg : env "c" * t ≠ 0 := by tauto
  have hscale := left_ne_zero_of_mul harg
  obtain ⟨hd, hd0, hdef, hval, hJ⟩ := ArctangentCoordinate.reciprocal L V harg hA
  have hx : (env "c" * t) * (env "c")⁻¹ = t := by field_simp
  refine ⟨hd, hd0, hasDerivAt_const _ _, ?_⟩
  simp only [hval, hx]
  refine ⟨by tauto, ?_, ?_, by simp [hscale]⟩
  · tauto
  · linear_combination -(P.pow t (env "m") * P.pow (env "d" + env "e" * t ^ 2) (env "q") *
      P.pow (env "a" + env "b" * I.arctan (env "c" * t)⁻¹) (env "p")) * hJ

/-- This substitution uses no registered heads. -/
def rubi05_03_04Rule110SubstituteBeforeTakingPowers.heads : List HeadSemantics := []

theorem rubi05_03_04Rule110SubstituteBeforeTakingPowers_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_04Rule110SubstituteBeforeTakingPowers.heads rubi05_03_04Rule110SubstituteBeforeTakingPowers .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule110SubstituteBeforeTakingPowers.heads], fun E _ =>
    rubi05_03_04Rule110SubstituteBeforeTakingPowers_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_03_04Rule110SubstituteBeforeTakingPowers_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_04Rule110SubstituteBeforeTakingPowers.heads rubi05_03_04Rule110SubstituteBeforeTakingPowers .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule110SubstituteBeforeTakingPowers.heads])
    (fun _ _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule110SubstituteBeforeTakingPowers_holds_of_laws (.complex_away_from_log_cut E) (.complex_away_from_log_cut E)
        nonzeroDerivativeMapsAreOpen_complex

example :
    let env : String → ℝ := fun k => if k = "m" then 1/2 else if k = "q" then 1/3 else if k = "c" then -2 else if k = "d" then 2 else if k = "e" then 3 else if k = "x" ∨ k = "a" then 1 else 0
    AllConditionsHold .real .real env rubi05_03_04Rule107SubstituteBeforeTakingPowers.conditions ∧
    TermIsDefined .real .real env rubi05_03_04Rule107SubstituteBeforeTakingPowers.body := by
  norm_num [rubi05_03_04Rule107SubstituteBeforeTakingPowers, rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real,
    Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]

example :
    let env : String → ℂ := fun k => if k = "m" then 1/2 else if k = "q" then 1/3 else if k = "c" then -2 else if k = "d" then 2 else if k = "e" then 3 else if k = "x" ∨ k = "a" then 1 else 0
    AllConditionsHold .complex .complex env rubi05_03_04Rule107SubstituteBeforeTakingPowers.conditions ∧
    TermIsDefined .complex .complex env rubi05_03_04Rule107SubstituteBeforeTakingPowers.body := by
  norm_num [rubi05_03_04Rule107SubstituteBeforeTakingPowers, rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex,
    Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]

example :
    let env : String → ℝ := fun k => if k = "m" then 1/2 else if k = "q" then 1/3 else if k = "c" then -2 else if k = "d" then 2 else if k = "e" then 3 else if k = "x" ∨ k = "a" then 1 else 0
    AllConditionsHold .real .real env rubi05_03_04Rule109SubstituteBeforeTakingPowers.conditions ∧
    TermIsDefined .real .real env rubi05_03_04Rule109SubstituteBeforeTakingPowers.body := by
  norm_num [rubi05_03_04Rule109SubstituteBeforeTakingPowers, rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real,
    Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]

example :
    let env : String → ℂ := fun k => if k = "m" then 1/2 else if k = "q" then 1/3 else if k = "c" then -2 else if k = "d" then 2 else if k = "e" then 3 else if k = "x" ∨ k = "a" then 1 else 0
    AllConditionsHold .complex .complex env rubi05_03_04Rule109SubstituteBeforeTakingPowers.conditions ∧
    TermIsDefined .complex .complex env rubi05_03_04Rule109SubstituteBeforeTakingPowers.body := by
  norm_num [rubi05_03_04Rule109SubstituteBeforeTakingPowers, rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex,
    Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]

example :
    let env : String → ℝ := fun k => if k = "m" then 1/2 else if k = "q" then 1/3 else if k = "c" then -2 else if k = "d" then 2 else if k = "e" then 3 else if k = "x" ∨ k = "a" then 1 else 0
    AllConditionsHold .real .real env rubi05_03_04Rule110SubstituteBeforeTakingPowers.conditions ∧
    TermIsDefined .real .real env rubi05_03_04Rule110SubstituteBeforeTakingPowers.body := by
  norm_num [rubi05_03_04Rule110SubstituteBeforeTakingPowers, rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real,
    Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]

example :
    let env : String → ℂ := fun k => if k = "m" then 1/2 else if k = "q" then 1/3 else if k = "c" then -2 else if k = "d" then 2 else if k = "e" then 3 else if k = "x" ∨ k = "a" then 1 else 0
    AllConditionsHold .complex .complex env rubi05_03_04Rule110SubstituteBeforeTakingPowers.conditions ∧
    TermIsDefined .complex .complex env rubi05_03_04Rule110SubstituteBeforeTakingPowers.body := by
  norm_num [rubi05_03_04Rule110SubstituteBeforeTakingPowers, rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex,
    Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]

end OSR.Rubi
