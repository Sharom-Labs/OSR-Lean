module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules005To013
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter07.Section07_02_06.ProofsRules005To013OfSqrtOfLinearInArccoshOfQuadraticBinomialInClosedFormPart2
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.IntegerLiterals

@[expose] public section

/-!
# Rules of section 7.2.6 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex :
    rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts (by decide) (.inl (by decide)) (.inr rfl)

theorem rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex :
    rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex :
    rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts (by decide) (.inl (by decide)) (.inr rfl)

theorem rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex :
    rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex :
    rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts (by decide) (.inl (by decide)) (.inr rfl)

theorem rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex :
    rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

/-- The release condition `b ≠ 0` suffices for the constant principal square root. -/
theorem rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm_holds_complex :
    rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads .complex := by
  have h := rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex
  refine ⟨h.1, fun E hE => ?_⟩
  obtain ⟨hcut, hzero, hbody⟩ := h.2 E hE
  have himpl (env : String → ℂ)
      (hc : ∀ c ∈ rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.conditions,
        ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex env c) :
      ∀ c ∈ rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.conditions,
        ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex env c := by
    simp only [rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.forall_mem_cons, List.not_mem_nil, and_true,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
      Expr.variesWith, Expr.varList, List.contains_nil, List.any_eq_false, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, intValue_complex_two, complex_sqrt_eq_zero, true_and] at hc ⊢
    norm_num [intValue_complex_two, complex_sqrt_eq_zero] at hc ⊢
    tauto
  refine ⟨by simp [rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm], fun env hc => hzero env (himpl env hc), ?_⟩
  intro env hc
  exact hbody env (himpl env hc)

/-- The release condition `b ≠ 0` suffices for the constant principal square root. -/
theorem rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm_holds_complex :
    rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads .complex := by
  have h := rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex
  refine ⟨h.1, fun E hE => ?_⟩
  obtain ⟨hcut, hzero, hbody⟩ := h.2 E hE
  have himpl (env : String → ℂ)
      (hc : ∀ c ∈ rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.conditions,
        ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex env c) :
      ∀ c ∈ rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.conditions,
        ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex env c := by
    simp only [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.forall_mem_cons, List.not_mem_nil, and_true,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
      Expr.variesWith, Expr.varList, List.contains_nil, List.any_eq_false, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, intValue_complex_two, complex_sqrt_eq_zero, true_and] at hc ⊢
    norm_num [intValue_complex_two, complex_sqrt_eq_zero] at hc ⊢
    tauto
  refine ⟨by simp [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm], fun env hc => hzero env (himpl env hc), ?_⟩
  intro env hc
  exact hbody env (himpl env hc)

/-- The release condition `b ≠ 0` suffices for the constant principal square root. -/
theorem rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm_holds_complex :
    rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads .complex := by
  have h := rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex
  refine ⟨h.1, fun E hE => ?_⟩
  obtain ⟨hcut, hzero, hbody⟩ := h.2 E hE
  have himpl (env : String → ℂ)
      (hc : ∀ c ∈ rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.conditions,
        ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex env c) :
      ∀ c ∈ rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.conditions,
        ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex env c := by
    simp only [rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.forall_mem_cons, List.not_mem_nil, and_true,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
      Expr.variesWith, Expr.varList, List.contains_nil, List.any_eq_false, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, intValue_complex_two, complex_sqrt_eq_zero, true_and] at hc ⊢
    norm_num [intValue_complex_two, complex_sqrt_eq_zero] at hc ⊢
    tauto
  refine ⟨by simp [rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm], fun env hc => hzero env (himpl env hc), ?_⟩
  intro env hc
  exact hbody env (himpl env hc)

/-- The release condition `b ≠ 0` suffices for the constant principal square root. -/
theorem rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm_holds_complex :
    rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads .complex := by
  have h := rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex
  refine ⟨h.1, fun E hE => ?_⟩
  obtain ⟨hcut, hzero, hbody⟩ := h.2 E hE
  have himpl (env : String → ℂ)
      (hc : ∀ c ∈ rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.conditions,
        ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex env c) :
      ∀ c ∈ rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.conditions,
        ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex env c := by
    simp only [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.forall_mem_cons, List.not_mem_nil, and_true,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
      Expr.variesWith, Expr.varList, List.contains_nil, List.any_eq_false, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, intValue_complex_two, complex_sqrt_eq_zero, true_and] at hc ⊢
    norm_num [intValue_complex_two, complex_sqrt_eq_zero] at hc ⊢
    tauto
  refine ⟨by simp [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm], fun env hc => hzero env (himpl env hc), ?_⟩
  intro env hc
  exact hbody env (himpl env hc)

/-- The release condition `b ≠ 0` suffices for the constant principal square root. -/
theorem rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm_holds_complex :
    rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads .complex := by
  have h := rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex
  refine ⟨h.1, fun E hE => ?_⟩
  obtain ⟨hcut, hzero, hbody⟩ := h.2 E hE
  have himpl (env : String → ℂ)
      (hc : ∀ c ∈ rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.conditions,
        ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex env c) :
      ∀ c ∈ rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.conditions,
        ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex env c := by
    simp only [rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm, rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.forall_mem_cons, List.not_mem_nil, and_true,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
      Expr.variesWith, Expr.varList, List.contains_nil, List.any_eq_false, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, intValue_complex_two, complex_sqrt_eq_zero, true_and] at hc ⊢
    norm_num [intValue_complex_two, complex_sqrt_eq_zero] at hc ⊢
    tauto
  refine ⟨by simp [rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm], fun env hc => hzero env (himpl env hc), ?_⟩
  intro env hc
  exact hbody env (himpl env hc)

/-- The release condition `b ≠ 0` suffices for the constant principal square root. -/
theorem rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm_holds_complex :
    rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads .complex := by
  have h := rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex
  refine ⟨h.1, fun E hE => ?_⟩
  obtain ⟨hcut, hzero, hbody⟩ := h.2 E hE
  have himpl (env : String → ℂ)
      (hc : ∀ c ∈ rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.conditions,
        ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex env c) :
      ∀ c ∈ rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.conditions,
        ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex env c := by
    simp only [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm, rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.forall_mem_cons, List.not_mem_nil, and_true,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
      Expr.variesWith, Expr.varList, List.contains_nil, List.any_eq_false, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, intValue_complex_two, complex_sqrt_eq_zero, true_and] at hc ⊢
    norm_num [intValue_complex_two, complex_sqrt_eq_zero] at hc ⊢
    tauto
  refine ⟨by simp [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm], fun env hc => hzero env (himpl env hc), ?_⟩
  intro env hc
  exact hbody env (himpl env hc)

end OSR.Rubi
