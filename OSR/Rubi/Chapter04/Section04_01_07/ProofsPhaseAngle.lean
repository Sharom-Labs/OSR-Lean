module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedPhaseAngle
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.Phase
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public section

/-! # Rubi section 4.1.7: a sum of a sine and a cosine as one sine -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewritingWhereAngleDefined_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) (A : PhaseAngleLaws I ⟨"rubi1", "Atan2"⟩) (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewritingWhereAngleDefined.conditions rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewritingWhereAngleDefined.body rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewritingWhereAngleDefined.result rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewritingWhereAngleDefined.integrals := by
  intro env hcs t hF
  simp [rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewritingWhereAngleDefined, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  have hd : I.ext.headDefined ⟨"rubi1", "Atan2"⟩ [env "c", env "d"] := by tauto
  obtain ⟨hr, h⟩ := A.dom _ _ hd
  have e : ∀ v, I.root (env "c" ^ 2 + env "d" ^ 2) 2 * I.sin (I.ext.head ⟨"rubi1", "Atan2"⟩ [env "c", env "d"] + env "e" + env "f" * v) =
      env "c" * I.sin (env "e" + env "f" * v) + env "d" * I.cos (env "e" + env "f" * v) := fun v => by
    rw [add_assoc, A.sin_add _ _ _ h]
  simp only [e]
  exact ⟨⟨⟨hr, hd⟩, hF⟩, fun Φ hΦ => hΦ⟩

theorem rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewritingWhereAngleDefined_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewritingWhereAngleDefined.heads rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewritingWhereAngleDefined .real :=
  ⟨atan2_allHeadsHaveMeaning_real, fun E hE => rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewritingWhereAngleDefined_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PhaseAngleLaws.real hE) (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewritingWhereAngleDefined_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewritingWhereAngleDefined.heads rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewritingWhereAngleDefined .complex := .of_off_all_cuts (by decide) <|
  ⟨atan2_allHeadsHaveMeaning_complex, fun E hE => rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewritingWhereAngleDefined_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PhaseAngleLaws.complex hE) (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
