module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules004To018
public import OSR.Toolkit.Phase
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `a + √(b² + c²) cos (u - Atan2[b, c])` is `a + b cos u + c sin u`. -/
theorem Section04_01_06.cosine_phase_shift_eq_cosine_add_sine (A : PhaseAngleLaws I ⟨"rubi1", "Atan2"⟩) {b c : 𝕜} (h : b ^ 2 + c ^ 2 ≠ 0) (a u : 𝕜) :
    a + I.root (b ^ 2 + c ^ 2) 2 * I.cos (u + -I.ext.head ⟨"rubi1", "Atan2"⟩ [b, c]) =
      a + b * I.cos u + c * I.sin u := by
  rw [A.cos_sub _ _ _ h, add_assoc]

theorem rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewriting_holds_of_laws (K : PowerDerivativeLaws I P) (A : PhaseAngleLaws I ⟨"rubi1", "Atan2"⟩)
    (N : ∀ x y : 𝕜, x ≠ 0 → x ^ 2 + y ^ 2 ≠ 0) (R : ∀ x y : 𝕜, I.rootDefined (x ^ 2 + y ^ 2) 2)
    (D : ∀ x y : 𝕜, x ^ 2 + y ^ 2 ≠ 0 → I.ext.headDefined ⟨"rubi1", "Atan2"⟩ [x, y]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewriting.conditions rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewriting.body rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewriting.result rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, K.pow_two,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have h : b ^ 2 + c ^ 2 ≠ 0 := N _ _ (by tauto)
  simp only [Section04_01_06.cosine_phase_shift_eq_cosine_add_sine A h]
  exact ⟨⟨⟨⟨R _ _, D _ _ h⟩, hF.1⟩, hF.2⟩, fun Φ hΦ => hΦ⟩

theorem rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewriting.heads rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewriting .real :=
  ⟨atan2_allHeadsHaveMeaning_real, fun E hE => rubi04_01_06Rule004OneOverSqrtOfLinearInCosAndSinRewriting_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PhaseAngleLaws.real hE)
    (fun x y h => by positivity)
    (fun x y => ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), by positivity⟩)
    (fun _ _ => atan2_defined_real hE)⟩

theorem rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting_holds_of_laws (K : PowerDerivativeLaws I P) (A : PhaseAngleLaws I ⟨"rubi1", "Atan2"⟩) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting.conditions rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting.body rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting.result rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, K.pow_two] at hcs hF ⊢
  have hd : I.ext.headDefined ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] := by tauto
  simp only [Section04_01_06.cosine_phase_shift_eq_cosine_add_sine A (A.dom _ _ hd).2]
  exact ⟨⟨⟨(A.dom _ _ hd).1, hd⟩, hF⟩, fun Φ hΦ => hΦ⟩

theorem rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting.heads rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting .real :=
  ⟨atan2_allHeadsHaveMeaning_real, fun E hE => rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PhaseAngleLaws.real hE)⟩

theorem rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting.heads rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨atan2_allHeadsHaveMeaning_complex, fun E hE =>
    rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PhaseAngleLaws.complex hE)⟩

theorem rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting_holds_of_laws (K : PowerDerivativeLaws I P) (A : PhaseAngleLaws I ⟨"rubi1", "Atan2"⟩) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting.conditions rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting.body rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting.result rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, K.pow_two,
    K.pow_neg_one] at hcs hF ⊢
  have hd : I.ext.headDefined ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] := by tauto
  simp only [Section04_01_06.cosine_phase_shift_eq_cosine_add_sine A (A.dom _ _ hd).2]
  exact ⟨⟨⟨⟨(A.dom _ _ hd).1, hd⟩, hF.1⟩, hF.2⟩, fun Φ hΦ => hΦ⟩

theorem rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting.heads rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting .real :=
  ⟨atan2_allHeadsHaveMeaning_real, fun E hE => rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PhaseAngleLaws.real hE)⟩

theorem rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting.heads rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨atan2_allHeadsHaveMeaning_complex, fun E hE =>
    rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PhaseAngleLaws.complex hE)⟩

end

end OSR.Rubi
