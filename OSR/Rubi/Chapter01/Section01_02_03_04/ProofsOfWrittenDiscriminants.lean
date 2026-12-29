module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules039To044OfXPowerAndBinomialOverBinomialOrTrinomial
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules112To115AndUnreleasedRules119To120AndVersion4_16Rules011To084OfXPowerWithGeneralForms
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsWithPrincipalValues
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The literal distinct-root expansion with a nonzero discriminant -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem positive_quadratic (v : ℝ) : 0 < 1 + v + v ^ 2 := by
  nlinarith [sq_nonneg (v + 1 / 2)]

/-- The printed formula tested with the unmodified original selectors. -/
def rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansion with
    id := rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:113"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .int (.var "n"),
      .gt (.var "n") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The square root of a nonzero constant discriminant is nonzero over `ℂ`. -/
theorem rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAsPrinted_holds_complex :
    rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  have hw := rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAnyCoefficients_holds_complex
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansion, rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAnyCoefficients] at hw ⊢
  intro env hc
  apply hw env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, intValue?_eq_some_iff, FieldInterpretation.complex, complex_sqrt_eq_zero] at hc ⊢
  norm_num [Expr.varList, complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The integrand is regular at `1` with `a = b = c = 1`, but the real residual has no value. -/
theorem rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAsPrinted
  let env : String → ℝ := fun key => if key = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansion, env]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [r, rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansion, env, hv, hv.ne', positive_quadratic v]
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- The printed formula tested with the unmodified original selectors. -/
def rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansion with
    id := rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:119"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "q") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The square root of a nonzero constant discriminant is nonzero over `ℂ`. -/
theorem rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted_holds_complex :
    rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  have hw := rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAnyCoefficients_holds_complex
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansion, rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAnyCoefficients] at hw ⊢
  intro env hc
  apply hw env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, intValue?_eq_some_iff, FieldInterpretation.complex, complex_sqrt_eq_zero] at hc ⊢
  norm_num [Expr.varList, complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The integrand is regular at `1` with `a = b = c = 1`, but the real residual has no value. -/
theorem rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted
  let env : String → ℝ := fun key => if key = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansion, env]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [r, rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansion, env, hv, hv.ne', positive_quadratic v]
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

end OSR.Rubi
