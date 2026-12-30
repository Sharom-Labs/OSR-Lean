module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_05.ProofsLinearHarmonicAtPhaseCut

public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules007To008
public import OSR.Toolkit.Phase
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting_holds_of_laws (K : PowerDerivativeLaws I P) (A : PhaseAngleLaws I ⟨"rubi1", "Atan2"⟩)
    (B : ScaledPower I P) (h2 : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting.conditions rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting.body rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting.result rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, K.pow_two,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  have hr : I.lt 0 (a ^ 2 + b ^ 2) := by tauto
  have hd : I.ext.headDefined ⟨"rubi1", "Atan2"⟩ [a, b] := by tauto
  have h := B.ne _ hr
  simp only [← A.cos_sub a b _ h, B.dom _ _ _ hr] at hF ⊢
  rw [B.pow _ _ _ hr hF.self_of_nhds]
  have h1 := B.base _ (n * 2⁻¹) hr
  exact ⟨⟨hd, hF⟩, fun Φ hΦ => ⟨⟨Or.inl h2, h1⟩, hΦ.const_mul _⟩⟩

theorem rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting.heads rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting .real :=
  ⟨atan2_allHeadsHaveMeaning_real, fun E hE =>
    rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PhaseAngleLaws.real hE) (ScaledPower.real E)
      two_ne_zero⟩

theorem rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting.heads rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨atan2_allHeadsHaveMeaning_complex, fun E hE =>
    rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PhaseAngleLaws.complex hE) (ScaledPower.complex E)
      two_ne_zero⟩

end

end OSR.Rubi
