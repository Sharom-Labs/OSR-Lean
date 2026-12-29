module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules022To038WithPowersOfBinomial
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsBinomialAndTrinomialExpansionsWithWrittenPoles
import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValues
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The literal distinct-root expansion with a nonzero discriminant -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem positive_quadratic (v : ℝ) : 0 < 1 + v + v ^ 2 := by
  nlinarith [sq_nonneg (v + 1 / 2)]

/-- The printed formula tested with the unmodified original selectors. -/
def rubi01_02_03_03Rule026BinomialOverTrinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_03_03Rule026BinomialOverTrinomialExpansion with
    id := rubi01_02_03_03Rule026BinomialOverTrinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:68"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .or (.or (.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (.nint (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.ge (.int 0) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The square root of a nonzero constant discriminant is nonzero over `ℂ`. -/
theorem rubi01_02_03_03Rule026BinomialOverTrinomialExpansionAsPrinted_holds_complex :
    rubi01_02_03_03Rule026BinomialOverTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  have hw := rubi01_02_03_03Rule026BinomialOverTrinomialExpansionWithWrittenPoles_holds_complex
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, rubi01_02_03_03Rule026BinomialOverTrinomialExpansionAsPrinted, rubi01_02_03_03Rule026BinomialOverTrinomialExpansion, rubi01_02_03_03Rule026BinomialOverTrinomialExpansionWithWrittenPoles,
    rubi01_02_03_03Rule026BinomialOverTrinomialExpansionNondegenerate] at hw ⊢
  intro env hc
  apply hw env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, intValue?_eq_some_iff, FieldInterpretation.complex, complex_sqrt_eq_zero] at hc ⊢
  norm_num [Expr.varList, complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The integrand is regular at `1` with `a = b = c = 1`, but the real residual has no value. -/
theorem rubi01_02_03_03Rule026BinomialOverTrinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_03Rule026BinomialOverTrinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_03_03Rule026BinomialOverTrinomialExpansionAsPrinted
  let env : String → ℝ := fun key => if key = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_03_03Rule026BinomialOverTrinomialExpansionAsPrinted, rubi01_02_03_03Rule026BinomialOverTrinomialExpansion, env]
    intro k hk
    have h := (intValue?_eq_some_iff _ _).1 hk
    exact InterpretationLaws.not_exists_int_and_of_not_dvd (Q := fun _ => True) 1 2 (by decide) (by norm_num : (1 / 2 : ℝ) * (2 : ℤ) = (1 : ℤ)) ⟨k, h, trivial⟩
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [r, rubi01_02_03_03Rule026BinomialOverTrinomialExpansionAsPrinted, rubi01_02_03_03Rule026BinomialOverTrinomialExpansion, env, hv, hv.ne', positive_quadratic v]
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_03_03Rule026BinomialOverTrinomialExpansionAsPrinted, rubi01_02_03_03Rule026BinomialOverTrinomialExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- The printed formula tested with the unmodified original selectors. -/
def rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansion with
    id := rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:70"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .nint (.var "q"),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The square root of a nonzero constant discriminant is nonzero over `ℂ`. -/
theorem rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAsPrinted_holds_complex :
    rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  have hw := rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAnyCoefficients_holds_complex
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansion, rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAnyCoefficients] at hw ⊢
  intro env hc
  apply hw env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, intValue?_eq_some_iff, FieldInterpretation.complex, complex_sqrt_eq_zero] at hc ⊢
  norm_num [Expr.varList, complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- The integrand is regular at `1` with `a = b = c = 1`, but the real residual has no value. -/
theorem rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAsPrinted
  let env : String → ℝ := fun key => if key = "n2" then 2 else if key = "q" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansion, env]
    intro k hk
    have h := (intValue?_eq_some_iff _ _).1 hk
    exact InterpretationLaws.not_exists_int_and_of_not_dvd (Q := fun _ => True) 1 2 (by decide) (by norm_num : (1 / 2 : ℝ) * (2 : ℤ) = (1 : ℤ)) ⟨k, h, trivial⟩
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [r, rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansion, env, hv, hv.ne', positive_quadratic v]
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

end OSR.Rubi
