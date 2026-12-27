module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedPhaseAngle
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.Phase
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRules004To017OfSqrtOfLinearInCosAndSinByRewriting

@[expose] public section

/-! # Rubi section 4.1.6: a sum of a cosine and a sine as one cosine -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewritingWhereAngleDefined_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) (A : PhaseAngleLaws I ⟨"rubi1", "Atan2"⟩) (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewritingWhereAngleDefined.conditions rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewritingWhereAngleDefined.body rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewritingWhereAngleDefined.result rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewritingWhereAngleDefined.integrals := by
  intro env hcs t hF
  simp [rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewritingWhereAngleDefined, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  have hd : I.ext.headDefined ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] := by tauto
  obtain ⟨hr, h⟩ := A.dom _ _ hd
  simp only [Section04_01_06.cosine_phase_shift_eq_cosine_add_sine A h]
  exact ⟨⟨⟨⟨hr, hd⟩, hF.1⟩, hF.2⟩, fun Φ hΦ => hΦ⟩

theorem rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewritingWhereAngleDefined_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewritingWhereAngleDefined.heads rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewritingWhereAngleDefined .real :=
  ⟨atan2_allHeadsHaveMeaning_real, fun E hE => rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewritingWhereAngleDefined_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PhaseAngleLaws.real hE) (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewritingWhereAngleDefined_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewritingWhereAngleDefined.heads rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewritingWhereAngleDefined .complex := .of_off_all_cuts (by decide) <|
  ⟨atan2_allHeadsHaveMeaning_complex, fun E hE => rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewritingWhereAngleDefined_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PhaseAngleLaws.complex hE) (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
