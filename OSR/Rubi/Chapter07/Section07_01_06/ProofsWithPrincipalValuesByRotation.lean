module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules005To009
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter07.Section07_01_06.ProofsRules005To009OfSqrtOfLinearInArcsinhOfQuadraticBinomialInClosedForm
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.IntegerLiterals

@[expose] public section

/-!
# Rules of section 7.1.6 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate_holds_complex :
    rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

/-- The release condition `b ≠ 0` suffices for the constant principal square root. -/
theorem rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm_holds_complex :
    rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads .complex := by
  have h := rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate_holds_complex
  refine ⟨h.1, fun E hE => ?_⟩
  obtain ⟨hcut, hzero, hbody⟩ := h.2 E hE
  have himpl (env : String → ℂ)
      (hc : ∀ c ∈ rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.conditions,
        ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex env c) :
      ∀ c ∈ rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.conditions,
        ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex env c := by
    simp only [rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm, rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate, List.forall_mem_cons, List.not_mem_nil, and_true,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
      Expr.variesWith, Expr.varList, List.contains_nil, List.any_eq_false, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, intValue_complex_two, complex_sqrt_eq_zero, true_and] at hc ⊢
    norm_num [intValue_complex_two, complex_sqrt_eq_zero] at hc ⊢
    tauto
  refine ⟨by simp [rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm], fun env hc => hzero env (himpl env hc), ?_⟩
  intro env hc
  exact hbody env (himpl env hc)

end OSR.Rubi
