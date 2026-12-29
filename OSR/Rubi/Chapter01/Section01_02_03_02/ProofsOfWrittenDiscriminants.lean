module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules005To041AndVersion4_16Rule006
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsScaledTrinomialPoleExpansions
import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsWithPrincipalValues
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The literal distinct-root expansion with a nonzero discriminant -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem positive_quadratic (v : ℝ) : 0 < 1 + v + v ^ 2 := by
  nlinarith [sq_nonneg (v + 1 / 2)]

/-- The printed formula tested with the unmodified original selectors. -/
def rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_03_02Rule025XPowerOverTrinomialExpansion with
    id := rubi01_02_03_02Rule025XPowerOverTrinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:35"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .int (.var "n"),
      .gt (.var "n") (.int 0),
      .ge (.var "m") (.var "n"),
      .ne (.var "d") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The square root of a nonzero constant discriminant is nonzero over `ℂ`. -/
theorem rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAsPrinted_holds_complex :
    rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  have hw := rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors_holds_complex
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_02Rule025XPowerOverTrinomialExpansion, rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors , rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficients] at hw ⊢
  intro env hc
  apply hw env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, intValue?_eq_some_iff, FieldInterpretation.complex, complex_sqrt_eq_zero] at hc ⊢
  norm_num [Expr.varList, complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The integrand is regular at `1` with `a = b = c = 1`, but the real residual has no value. -/
theorem rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAsPrinted
  let env : String → ℝ := fun key => if key = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_02Rule025XPowerOverTrinomialExpansion, env]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [r, rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_02Rule025XPowerOverTrinomialExpansion, env, hv, hv.ne', positive_quadratic v]
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_02Rule025XPowerOverTrinomialExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- The printed formula tested with the unmodified original selectors. -/
def rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_03_02Rule026XPowerOverTrinomialExpansion with
    id := rubi01_02_03_02Rule026XPowerOverTrinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:36"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .int (.var "n"),
      .gt (.var "n") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The square root of a nonzero constant discriminant is nonzero over `ℂ`. -/
theorem rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAsPrinted_holds_complex :
    rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  have hw := rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors_holds_complex
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_02Rule026XPowerOverTrinomialExpansion, rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors , rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficients] at hw ⊢
  intro env hc
  apply hw env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, intValue?_eq_some_iff, FieldInterpretation.complex, complex_sqrt_eq_zero] at hc ⊢
  norm_num [Expr.varList, complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The integrand is regular at `1` with `a = b = c = 1`, but the real residual has no value. -/
theorem rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAsPrinted
  let env : String → ℝ := fun key => if key = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_02Rule026XPowerOverTrinomialExpansion, env]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [r, rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_02Rule026XPowerOverTrinomialExpansion, env, hv, hv.ne', positive_quadratic v]
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_02Rule026XPowerOverTrinomialExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- The printed formula tested with the unmodified original selectors. -/
def rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_03_02Rule034XPowerOverTrinomialExpansion with
    id := rubi01_02_03_02Rule034XPowerOverTrinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:39"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The square root of a nonzero constant discriminant is nonzero over `ℂ`. -/
theorem rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAsPrinted_holds_complex :
    rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  have hw := rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAnyCoefficients_holds_complex
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_02Rule034XPowerOverTrinomialExpansion, rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAnyCoefficients] at hw ⊢
  intro env hc
  apply hw env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, intValue?_eq_some_iff, FieldInterpretation.complex, complex_sqrt_eq_zero] at hc ⊢
  norm_num [Expr.varList, complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The integrand is regular at `1` with `a = b = c = 1`, but the real residual has no value. -/
theorem rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAsPrinted
  let env : String → ℝ := fun key => if key = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_02Rule034XPowerOverTrinomialExpansion, env]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [r, rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_02Rule034XPowerOverTrinomialExpansion, env, hv, hv.ne', positive_quadratic v]
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_03_02Rule034XPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_02Rule034XPowerOverTrinomialExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

end OSR.Rubi
