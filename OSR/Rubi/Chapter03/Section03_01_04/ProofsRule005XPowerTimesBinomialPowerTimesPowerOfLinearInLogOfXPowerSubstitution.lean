module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
public import OSR.Toolkit.NonzeroFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRule005OfXPowerAndBinomialPowerAndPowerOfLinearInLogOfXPowerBySubstitution
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.BranchCutSubstitution
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.OffLogLaws

@[expose] public section

/-!
# Rubi section 3.1.4: rules over ℝ and, off their branch cuts, over ℂ
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (h1 : LogDerivativeLaws I) (h2 : PowerAlgebraLaws I P) (h3 : StrictOrderLaws I) (N : OrderImpliesNonzeroLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.conditions
      rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.body rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.result
      rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.integrals
      rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.substs := fun env h =>
  rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate_holds_of_laws I P K h1 h2 h3 env (by
    simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.heads rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.heads], fun E _ =>
    rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (PowerAlgebraLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E) (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.heads rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.heads])
    (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E _ =>
      rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) (PowerAlgebraLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

end OSR.Rubi
