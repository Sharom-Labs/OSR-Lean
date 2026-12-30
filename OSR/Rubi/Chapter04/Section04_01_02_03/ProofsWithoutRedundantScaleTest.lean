module

public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules010To018
public import OSR.Toolkit.ComplexSquareRatioCondition
import OSR.Rubi.Chapter04.Section04_01_02_03.ProofsWithPrincipalValuesByRotation

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The printed nonzero differences of squares already keep the endpoint root from vanishing. -/
def rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedFormWithoutRedundantScaleTest : CalculusRule :=
  { rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedForm with
    id := "integration.rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedFormWithoutRedundantScaleTest"
    conditions := rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedForm.conditions.dropLast }

noncomputable def rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedFormWithoutRedundantScaleTest.heads : List HeadSemantics := rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedForm.heads

/-- Dropping the redundant endpoint test does not change the source, result, or cut chart. -/
theorem rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedFormWithoutRedundantScaleTest_holds_complex :
    rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedFormWithoutRedundantScaleTest.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedFormWithoutRedundantScaleTest.heads .complex := by
  refine holds_complex_antiderivative_of_implied_conditions rfl (fun E env hc q hq => ?_) rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedForm_holds_complex
  have heq : rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedForm.conditions = rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedFormWithoutRedundantScaleTest.conditions ++ [ratioRootNonzero "a" "b" "c" "d"] := rfl
  rw [heq, List.mem_append, List.mem_singleton] at hq
  rcases hq with hm | rfl
  · exact hc _ hm
  · exact ratioRootNonzero_of_squareDifferenceNonzero E env "a" "b" "c" "d"
      (hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

/-- The weaker statement has a defined complex source. -/
theorem rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedFormWithoutRedundantScaleTest_instance :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let r := rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedFormWithoutRedundantScaleTest
    (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues I P .complex squareRatioSample c) ∧
    HasValueOffCuts I P .complex r.varyingVariables (Function.update squareRatioSample "x" 0) r.body := by
  have hroot : (2 + Complex.I : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.cpow_eq_zero_iff]
    norm_num [Complex.ext_iff]
  have hi : ∃ k : ℤ, (-1 : ℂ) = ↑k := ⟨-1, by norm_num⟩
  norm_num [rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedFormWithoutRedundantScaleTest, rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedForm, squareRatioSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Expr.closed, intValue?_eq_some_iff,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
    PrincipalDomain.complex, squareRatioSample_sin, squareRatioSample_csc,
    Complex.cpow_two, Complex.slitPlane, ComplexFunctions.sqrt, Complex.cpow_eq_zero_iff, Complex.ext_iff]
  norm_num [Complex.ext_iff] at hroot
  tauto

end OSR.Rubi
