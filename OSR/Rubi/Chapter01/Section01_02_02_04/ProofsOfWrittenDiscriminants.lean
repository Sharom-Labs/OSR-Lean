module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules037To048OfXPowerTimesQuadraticBinomialPowerOverQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules049To060OfXPowerTimesQuadraticBinomialPowerOverQuartic
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsQuarticPartialFractionsWithWeights
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The literal distinct-root expansion with a nonzero discriminant -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem positive_quartic (v : ℝ) : 0 < 1 + v ^ 2 + v ^ 4 := by
  positivity

/-- The printed formula tested with the unmodified original selectors. -/
def rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion with
    id := rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:86"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The square root of a nonzero constant discriminant is nonzero over `ℂ`. -/
theorem rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAsPrinted_holds_complex :
    rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  have hw := rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents_holds_complex
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion, rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents] at hw ⊢
  intro env hc
  apply hw env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, intValue?_eq_some_iff, FieldInterpretation.complex, complex_sqrt_eq_zero] at hc ⊢
  norm_num [Expr.varList, complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The integrand is regular at `1` with `a = b = c = 1`, but the real residual has no value. -/
theorem rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAsPrinted
  let env : String → ℝ := fun _ => 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion, env]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    have hv4 : PowerExtension.real.pow v 4 = v ^ 4 := by
      simpa using (PowerDerivativeLaws.real.pow_int v 4)
    real_defined [r, rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion, env, hv, hv.ne', hv4, (positive_quartic v).ne']
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- The printed formula tested with the unmodified original selectors. -/
def rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion with
    id := rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:88"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "q") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The square root of a nonzero constant discriminant is nonzero over `ℂ`. -/
theorem rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted_holds_complex :
    rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  have hw := rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_complex
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents] at hw ⊢
  intro env hc
  apply hw env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, intValue?_eq_some_iff, FieldInterpretation.complex, complex_sqrt_eq_zero] at hc ⊢
  norm_num [Expr.varList, complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The integrand is regular at `1` with `a = b = c = 1`, but the real residual has no value. -/
theorem rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted
  let env : String → ℝ := fun _ => 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, env]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    have hv4 : PowerExtension.real.pow v 4 = v ^ 4 := by
      simpa using (PowerDerivativeLaws.real.pow_int v 4)
    real_defined [r, rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, env, hv, hv.ne', hv4, (positive_quartic v).ne']
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

end OSR.Rubi
