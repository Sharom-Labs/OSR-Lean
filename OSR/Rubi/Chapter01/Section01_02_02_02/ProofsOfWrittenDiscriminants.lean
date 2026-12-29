module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsQuarticTrinomialPartialFractions
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsQuarticTrinomialPartialFractionsAnyWeight
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The literal distinct-root expansion with a nonzero discriminant -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem positive_quartic (v : ℝ) : 0 < 1 + v ^ 2 + v ^ 4 := by
  positivity

/-- The printed formula tested with the unmodified original selectors. -/
def rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansion with
    id := rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:26"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ge (.var "m") (.int 2),
      .ne (.var "d") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The square root of a nonzero constant discriminant is nonzero over `ℂ`. -/
theorem rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsPrinted_holds_complex :
    rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  have hw := rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficientsAtWrittenRoots_holds_complex
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansion, rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficientsAtWrittenRoots] at hw ⊢
  intro env hc
  apply hw env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, intValue?_eq_some_iff, FieldInterpretation.complex, complex_sqrt_eq_zero] at hc ⊢
  norm_num [Expr.varList, complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The integrand is regular at `1` with `a = b = c = 1`, but the real residual has no value. -/
theorem rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsPrinted
  let env : String → ℝ := fun key => if key = "m" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansion, env]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    have hv4 : PowerExtension.real.pow v 4 = v ^ 4 := by
      simpa using (PowerDerivativeLaws.real.pow_int v 4)
    real_defined [r, rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansion, env, hv, hv.ne', hv4, (positive_quartic v).ne']
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- The printed formula tested with the unmodified original selectors. -/
def rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansion with
    id := rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:33"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The square root of a nonzero constant discriminant is nonzero over `ℂ`. -/
theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsPrinted_holds_complex :
    rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  have hw := rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_complex
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansion, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents] at hw ⊢
  intro env hc
  apply hw env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, intValue?_eq_some_iff, FieldInterpretation.complex, complex_sqrt_eq_zero] at hc ⊢
  norm_num [Expr.varList, complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The integrand is regular at `1` with `a = b = c = 1`, but the real residual has no value. -/
theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsPrinted
  let env : String → ℝ := fun key => if key = "m" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansion, env]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    have hv4 : PowerExtension.real.pow v 4 = v ^ 4 := by
      simpa using (PowerDerivativeLaws.real.pow_int v 4)
    real_defined [r, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansion, env, hv, hv.ne', hv4, (positive_quartic v).ne']
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- The printed formula tested with the unmodified original selectors. -/
def rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansion with
    id := rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:27"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The square root of a nonzero constant discriminant is nonzero over `ℂ`. -/
theorem rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsPrinted_holds_complex :
    rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  have hw := rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_complex
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansion, rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents] at hw ⊢
  intro env hc
  apply hw env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, intValue?_eq_some_iff, FieldInterpretation.complex, complex_sqrt_eq_zero] at hc ⊢
  norm_num [Expr.varList, complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The integrand is regular at `1` with `a = b = c = 1`, but the real residual has no value. -/
theorem rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsPrinted
  let env : String → ℝ := fun key => if key = "m" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansion, env]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    have hv4 : PowerExtension.real.pow v 4 = v ^ 4 := by
      simpa using (PowerDerivativeLaws.real.pow_int v 4)
    real_defined [r, rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansion, env, hv, hv.ne', hv4, (positive_quartic v).ne']
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

end OSR.Rubi
