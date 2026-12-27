module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRule075
public import OSR.Toolkit.Phase
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewriting_holds_of_laws (K : PowerDerivativeLaws I P) (A : PhaseAngleLaws I ⟨"rubi1", "Atan2"⟩)
    (N : ∀ x y : 𝕜, x ≠ 0 → x ^ 2 + y ^ 2 ≠ 0) (R : ∀ x y : 𝕜, I.rootDefined (x ^ 2 + y ^ 2) 2)
    (D : ∀ x y : 𝕜, x ^ 2 + y ^ 2 ≠ 0 → I.ext.headDefined ⟨"rubi1", "Atan2"⟩ [x, y]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewriting.conditions rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewriting.body rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewriting.result rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  have h : env "c" ^ 2 + env "d" ^ 2 ≠ 0 := N _ _ (by tauto)
  simp only [add_assoc (I.ext.head _ _), A.sin_add _ _ _ h]
  exact ⟨⟨⟨R _ _, D _ _ h⟩, hF⟩, fun Φ hΦ => hΦ⟩

theorem rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewriting_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewriting.heads rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewriting .real :=
  ⟨atan2_allHeadsHaveMeaning_real, fun E hE =>
    rubi04_01_07Rule075PowerOfQuadraticBinomialInLinearInSinAndCosRewriting_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PhaseAngleLaws.real hE)
      (fun x y h => by positivity)
      (fun x y => ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), by positivity⟩)
      (fun _ _ => atan2_defined_real hE)⟩

end

end OSR.Rubi
