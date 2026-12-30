module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules001To063WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult
import OSR.Toolkit.WithoutHeads

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private def originSample {𝕜 : Type} [Ring 𝕜] (s : String) : 𝕜 :=
  if s = "a" then 0 else if s = "p" then 2 else 1

/-- At `a=0`, `p=2`, and all other parameters one, the source is regular
near `x=1` where it has value `1/2`, but the written result divides by `a*d` and `a*c`. -/
theorem rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion_not_holds_real :
    ¬ rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion.HoldsForAllExponents .real := by
  let r := rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (originSample (𝕜 := ℝ)) 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion, originSample, FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_two]
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    have hs : Real.sqrt (v ^ 2) = v := Real.sqrt_sq hv.le
    real_defined [r, rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion, originSample, FieldInterpretation.real,
      Real.rpow_two, intValue?_eq_some_iff, hv, hv.ne', hs, show v + v ≠ 0 by positivity]
  · intro Φ
    real_defined [r, rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion, originSample, FieldInterpretation.real, PowerExtension.real]

/-- The same zero divisor persists over ℂ; the positive real sample is off the cuts. -/
theorem rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion_not_holds_complex :
    ¬ rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (originSample (𝕜 := ℂ)) 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · norm_num [r, rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion, originSample, FieldInterpretation.complex,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, intValue?_eq_some_iff, Complex.cpow_two]
  · have hn : ∀ᶠ v : ℂ in 𝓝 1, 0 < v.re :=
      Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds (by norm_num))
    have hcont : ContinuousAt (fun v : ℂ => v ^ 2) 1 := by fun_prop
    have hp : ∀ᶠ v : ℂ in 𝓝 1, v ^ 2 ∈ Complex.slitPlane :=
      hcont.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
    have hsqrt : ContinuousAt ComplexFunctions.sqrt ((1 : ℂ) ^ 2) :=
      continuousAt_cpow_const (b := (2 : ℂ)⁻¹) (by simp)
    have hsum : ContinuousAt (fun v : ℂ => v + ComplexFunctions.sqrt (v ^ 2)) 1 :=
      continuousAt_id.add (hsqrt.comp (g := ComplexFunctions.sqrt) (f := fun z : ℂ => z ^ 2) (x := 1) hcont)
    have he : ∀ᶠ v : ℂ in 𝓝 1, v + ComplexFunctions.sqrt (v ^ 2) ≠ 0 :=
      hsum.eventually_ne (by simp [complex_sqrt_one])
    filter_upwards [hn, hp, he] with v hv hp hz
    have hs : v ∈ Complex.slitPlane := Or.inl hv
    norm_num [r, rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion, originSample, FieldInterpretation.complex,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, intValue?_eq_some_iff, Complex.cpow_two,
      PrincipalDomain.complex, PowerExtension.complex, hs, hp, hz, Function.update, Expr.variesWith,
      Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles]
  · intro Φ
    norm_num [r, rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion, originSample, FieldInterpretation.complex,
      HasValueOffCuts, evalWithPowers, intValue?_eq_some_iff, PowerExtension.complex, assignmentWithIntegralValues, complex_sqrt_one,
      Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex]

/-- With zero intercept the conjugate factor is zero wherever the source has a value.
Keep the written source and integrate the reciprocal monomial there. -/
def rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroIntercept : CalculusRule :=
  { rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion with
    id := "integration.rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroIntercept"
    conditions := rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion.conditions ++ [.eq (.var "a") (.int 0)]
    result := .app2 .mul (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1))) (.var "I1")
    integrals := [("I1", .app2 .mul (.var "u") (.pow (.pow (.var "x") (.var "n")) (.int (-1))))] }

private theorem reciprocal_monomial_at_zero_intercept {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroIntercept.conditions
      rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroIntercept.body rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroIntercept.result rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroIntercept.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroIntercept, rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion, List.cons_append, List.nil_append,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "u" = u, env "d" = d, env "n" = n, env "c" = c, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨rfl, hbc, _, hd, _, hc, _, rfl⟩ := hc
  obtain ⟨⟨hn, _, hr⟩, hs⟩ := hF
  have hp := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 hn rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp.2, zero_add] at hr hs ⊢
  have hz := L.alg.ne_zero x n hn
  refine ⟨⟨hn, hz⟩, mul_ne_zero two_ne_zero hd, ?_⟩
  have he := L.root_sq _ hr
  generalize P.pow x n = Z at *
  generalize I.root (b * Z ^ 2) 2 = Y at *
  have hsame : c * Y = d * Z := by
    have hsquare : (c * Y - d * Z) * (d * Z + c * Y) = 0 := by
      linear_combination c ^ 2 * he + Z ^ 2 * hbc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsquare).resolve_right hs)
  rw [hsame, ← two_mul]
  field_simp

/-- The replacement does not divide by the zero intercept. -/
theorem rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroIntercept_holds_real : rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroIntercept.HoldsForAllExponents .real :=
  reciprocal_monomial_at_zero_intercept InterpretationLaws.real

/-- The same conjugate-factor argument holds off the written variable cuts. -/
theorem rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroIntercept_holds_complex : rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroIntercept.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (reciprocal_monomial_at_zero_intercept InterpretationLaws.complex)

/-- The zero-intercept recurrence also accepts an arbitrary written factor `u(x)`. -/
def rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroInterceptFunctionFactor : CalculusRule :=
  { rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroIntercept with
    id := "integration.rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroInterceptFunctionFactor"
    body := rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerateFunctionFactor.body
    independent := rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerateFunctionFactor.independent
    conditions := rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroIntercept.conditions.filter (conditionWithoutVariable "u")
    integrals := [("I1", .app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.pow (.var "x") (.var "n")) (.int (-1))))] }

noncomputable def rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroInterceptFunctionFactor.heads : List HeadSemantics := []

theorem rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroInterceptFunctionFactor_holds_real :
    rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroInterceptFunctionFactor.HoldsForAllExponentsWithHeads rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroInterceptFunctionFactor.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
    (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroIntercept_holds_real.off_all_cuts_real)

theorem rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroInterceptFunctionFactor_holds_complex :
    rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroInterceptFunctionFactor.HoldsForAllExponentsWithHeads rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroInterceptFunctionFactor.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
    (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide)
      (show rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroIntercept.HoldsOffAllCuts .complex from
        reciprocal_monomial_at_zero_intercept InterpretationLaws.complex))

end OSR.Rubi
