module

public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules024To033
public import OSR.Toolkit.ComplexSquareRatioCondition
import OSR.Rubi.Chapter04.Section04_05_02_02.ProofsWithPrincipalValuesByRotation

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The printed nonzero differences of squares already keep the endpoint root from vanishing. -/
def rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormWithoutRedundantScaleTest : CalculusRule :=
  { rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm with
    id := "integration.rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormWithoutRedundantScaleTest"
    conditions := rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.conditions.dropLast }

noncomputable def rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormWithoutRedundantScaleTest.heads : List HeadSemantics := rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.heads

/-- Dropping the redundant endpoint test does not change the source, result, or cut chart. -/
theorem rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormWithoutRedundantScaleTest_holds_complex :
    rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormWithoutRedundantScaleTest.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormWithoutRedundantScaleTest.heads .complex := by
  refine holds_complex_antiderivative_of_implied_conditions rfl (fun E env hc q hq => ?_) rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm_holds_complex
  have heq : rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.conditions = rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormWithoutRedundantScaleTest.conditions ++ [ratioRootNonzero "a" "b" "c" "d"] := rfl
  rw [heq, List.mem_append, List.mem_singleton] at hq
  rcases hq with hm | rfl
  · exact hc _ hm
  · exact ratioRootNonzero_of_squareDifferenceNonzero E env "a" "b" "c" "d"
      (hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

/-- The weaker statement has a defined complex source. -/
theorem rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormWithoutRedundantScaleTest_instance :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let r := rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormWithoutRedundantScaleTest
    (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues I P .complex squareRatioSample c) ∧
    HasValueOffCuts I P .complex r.varyingVariables (Function.update squareRatioSample "x" 0) r.body := by
  have hroot : (2 + -Complex.I : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.cpow_eq_zero_iff]
    norm_num [Complex.ext_iff]
  have hi : ∃ k : ℤ, (-1 : ℂ) = ↑k := ⟨-1, by norm_num⟩
  norm_num [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormWithoutRedundantScaleTest, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, squareRatioSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Expr.closed, intValue?_eq_some_iff,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
    PrincipalDomain.complex, squareRatioSample_sin, squareRatioSample_csc,
    Complex.cpow_two, Complex.slitPlane, ComplexFunctions.sqrt, Complex.cpow_eq_zero_iff, Complex.ext_iff]
  norm_num [Complex.ext_iff] at hroot
  tauto

end OSR.Rubi
