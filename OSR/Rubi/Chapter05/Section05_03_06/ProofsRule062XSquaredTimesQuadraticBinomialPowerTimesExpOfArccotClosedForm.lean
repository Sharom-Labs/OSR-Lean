module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules007To078
public import OSR.Toolkit.NonzeroFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter05.Section05_03_06.ProofsRules057To062OfExpOfArccotInClosedForm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.OffLogLaws
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-!
# Reduction formulas over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ

Each follows from the variant that asks for nonzero denominators, because the conditions of
the rule imply it.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (fc : TrigAndExpLaws I) (N : OrderImpliesNonzeroLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedForm.conditions
      rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedForm.body rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedForm.result := fun env h =>
  rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedFormNondegenerate_holds_of_laws I P K atc fc env (by
    have h3 : ∀ u, P.pow u 3 = u ^ 3 := fun u => by simpa using K.pow_int u 3
    simp [rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at h
    simp [rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, h3]
    implied_conditions N)

theorem rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedForm.heads rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedForm.heads], fun E _ =>
    rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedForm_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (TrigAndExpLaws.realWithHeads E)
      (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedForm.heads rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedForm.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_06Rule062XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotClosedForm_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (TrigAndExpLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

end OSR.Rubi
