module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules005To024
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter05.Section05_03_02.ProofsRules005To009WithPowersOfXBySubstitution
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.BranchCutSubstitution
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.OffLogLaws

@[expose] public section

/-!
# RUBI 5.3.2 #5 and #6 over ℝ and, off the branch cuts of their arctangents, over ℂ
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) (atc : ArctanDerivativeLaws I)
    (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution.conditions rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution.body rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution.result rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution.integrals
      rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution.substs := fun env h =>
  rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate_holds_of_laws I P K atc al oc env fun c hc =>
    h c (by simp [rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate] at hc; simp [rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution]; tauto)

theorem rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution.heads rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution.heads], fun E _ => rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
    (ArctanDerivativeLaws.real_with_heads E) (PowerAlgebraLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution.heads rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ => rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow
      (ArctanDerivativeLaws.complex_away_from_log_cut E) (PowerAlgebraLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E)

theorem rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) (atc : ArctanDerivativeLaws I)
    (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution.conditions rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution.body rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution.result rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution.integrals
      rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution.substs := fun env h =>
  rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate_holds_of_laws I P K atc al oc env fun c hc =>
    h c (by simp [rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate] at hc; simp [rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution]; tauto)

theorem rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution.heads rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution.heads], fun E _ => rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
    (ArctanDerivativeLaws.real_with_heads E) (PowerAlgebraLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution.heads rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ => rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow
      (ArctanDerivativeLaws.complex_away_from_log_cut E) (PowerAlgebraLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E)

end OSR.Rubi
