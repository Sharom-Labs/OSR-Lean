module

public import OSR.Rubi.Chapter03.Section03_05.ProofsRule041ExpOfLogOfFunctionRewriting
import OSR.Rubi.Chapter03.Section03_05.ProofsRules041To045ByRewriting

@[expose] public section

/-! # Exchanging two nonzero complex bases

Both powers are exponentials of the same product of principal logarithms. This
calculation uses values of constants, not derivatives of the logarithm on its cut.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem exchange_principal_bases (E : HeadInterpretation ℂ) (cs : List Condition) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let R := { rubi03_05Rule041ExpOfLogOfFunctionRewriting with conditions := cs }
    R.HoldsOnDomain I P (HasValueOffCuts I P .complex R.varyingVariables)
      (ConditionHoldsWithPrincipalValues I P .complex) R.body := by
  simp only [CalculusRule.HoldsOnDomain, rubi03_05Rule041ExpOfLogOfFunctionRewriting]
  intro env _ t hF
  simp [HasValueOffCuts, variableToThePowerATimesLogarithm, aTimesLogarithmOfVariable,
    variableExpression, Expr.variesWith, Expr.varList, Expr.closed, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, evalWithPowers,
    PrincipalDomain.complex, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, assignmentWithIntegralValues] at hF ⊢
  obtain ⟨hu, hf⟩ := hF
  refine ⟨⟨hf, hu⟩, fun Φ hΦ => ?_⟩
  have heq : env "u" ^ (env "a" * Complex.log (env "f")) =
      env "f" ^ (env "a" * Complex.log (env "u")) := by
    rw [Complex.cpow_def_of_ne_zero hu, Complex.cpow_def_of_ne_zero hf]
    congr 1
    ring
  exact heq ▸ hΦ

/-- The original rule already holds on its principal complex domain. -/
theorem rubi03_05Rule041ExpOfLogOfFunctionRewriting_holds_complex :
    rubi03_05Rule041ExpOfLogOfFunctionRewriting.HoldsForAllExponents .complex :=
  exchange_principal_bases HeadInterpretation.none _

/-- The real-domain variant needs no extra guard over ℂ either. -/
theorem rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined_holds_complex :
    rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined.HoldsForAllExponentsWithHeads
      rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined.heads .complex := by
  refine ⟨rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined_holds_off_all_cuts.1, fun E _ => ?_⟩
  refine ⟨?_, ?_, exchange_principal_bases E _⟩
  · exact fun hn => (hn rfl).elim
  · exact fun _ _ _ _ _ hm => (List.not_mem_nil hm).elim

def expLogBaseExchangeSample (s : String) : ℂ :=
  if s = "f" then -1 else if s = "u" then 2 else 1

/-- A negative base in an actual instance of the original rule. -/
theorem rubi03_05Rule041ExpOfLogOfFunctionRewriting_negative_base_instance :
    (∀ c ∈ rubi03_05Rule041ExpOfLogOfFunctionRewriting.conditions,
      ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex expLogBaseExchangeSample c) ∧
    ∀ᶠ v : ℂ in 𝓝 0, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_05Rule041ExpOfLogOfFunctionRewriting.varyingVariables
      (Function.update expLogBaseExchangeSample "x" v) rubi03_05Rule041ExpOfLogOfFunctionRewriting.body := by
  constructor
  · intro c hc
    simp [rubi03_05Rule041ExpOfLogOfFunctionRewriting] at hc
    rcases hc with rfl | rfl <;>
      norm_num [expLogBaseExchangeSample, ConditionHoldsWithPrincipalValues, evalWithPowers,
        HasValueOffCuts, FieldInterpretation.complex]
  · refine Eventually.of_forall fun v => ?_
    norm_num [rubi03_05Rule041ExpOfLogOfFunctionRewriting, expLogBaseExchangeSample, HasValueOffCuts,
      variableToThePowerATimesLogarithm, aTimesLogarithmOfVariable, variableExpression, Expr.variesWith,
      Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.closed,
      FieldInterpretation.complex, PowerExtension.complex, evalWithPowers, PrincipalDomain.complex]

/-- The same nontrivial instance also meets the written definedness condition. -/
theorem rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined_negative_base_instance :
    (∀ c ∈ rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined.conditions,
      ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex expLogBaseExchangeSample c) ∧
    ∀ᶠ v : ℂ in 𝓝 0, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined.varyingVariables
      (Function.update expLogBaseExchangeSample "x" v) rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined.body := by
  refine ⟨?_, rubi03_05Rule041ExpOfLogOfFunctionRewriting_negative_base_instance.2⟩
  intro c hc
  obtain rfl := List.mem_singleton.1 hc
  norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, variableToThePowerATimesLogarithm,
    aTimesLogarithmOfVariable, variableExpression, expLogBaseExchangeSample, evalWithPowers,
    FieldInterpretation.complex, PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed]

/-- The principal-value result does not turn the integer-exponent evaluator into
    an evaluator of symbolic exponents. Its existing counterexample still applies. -/
theorem exp_log_base_exchange_principal_not_integer_domain :
    rubi03_05Rule041ExpOfLogOfFunctionRewriting.HoldsForAllExponents .complex ∧
    ¬ rubi03_05Rule041ExpOfLogOfFunctionRewriting.Holds .complex :=
  ⟨rubi03_05Rule041ExpOfLogOfFunctionRewriting_holds_complex,
    rubi03_05Rule041ExpOfLogOfFunctionRewriting_not_holds_complex_integer_exponents⟩

end OSR.Rubi
