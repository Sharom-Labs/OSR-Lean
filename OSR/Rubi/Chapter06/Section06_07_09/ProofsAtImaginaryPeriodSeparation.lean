module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules051To096WithHyperbolicFunctionsOfOtherArguments
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! # Hyperbolic partial fractions at a nonzero imaginary period -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def imaginaryPeriod : ℂ := (Real.pi : ℂ) * Complex.I

private theorem imaginaryPeriod_ne_zero : imaginaryPeriod ≠ 0 :=
  mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero

private theorem sinh_imaginaryPeriod : Complex.sinh imaginaryPeriod = 0 := by
  simp [imaginaryPeriod, Complex.sinh_mul_I]

private theorem cosh_imaginaryPeriod : Complex.cosh imaginaryPeriod = -1 := by
  simp [imaginaryPeriod, Complex.cosh_mul_I]

private def periodSample (s : String) : ℂ :=
  if s = "a" then 0 else if s = "c" then imaginaryPeriod else 1

local macro "period_sample" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, periodSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Expr.variesWith, Expr.varList, Expr.closed, Function.update, evalWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    PrincipalDomain.complex, Complex.cpow_ofNat, Complex.cpow_neg_one, intValue?_eq_some_iff,
    assignmentWithIntegralValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    imaginaryPeriod_ne_zero, sinh_imaginaryPeriod])

/-- The written intercept determinant need only be nonzero. -/
def rubi06_07_09Rule088TwoSechsExpansionAsPrinted : CalculusRule :=
  { rubi06_07_09Rule088TwoSechsExpansion with
    id := "integration.rubi06_07_09Rule088TwoSechsExpansionAsPrinted"
    legacyId := none
    conditions := [rubi06_07_09Rule088TwoSechsExpansion.conditions[0],
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

def rubi06_07_09Rule088TwoSechsExpansionAsPrinted.heads : List HeadSemantics := []

/-- The two affine arguments differ by `π i`, a zero of the written sinh divisor. -/
theorem rubi06_07_09Rule088TwoSechsExpansionAsPrinted_not_holds_complex :
    ¬ rubi06_07_09Rule088TwoSechsExpansionAsPrinted.HoldsForAllExponentsWithHeads rubi06_07_09Rule088TwoSechsExpansionAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := (h.2 E hE).2.2
  change rubi06_07_09Rule088TwoSechsExpansionAsPrinted.HoldsOnDomain _ _ _ _ rubi06_07_09Rule088TwoSechsExpansionAsPrinted.body at hr
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi06_07_09Rule088TwoSechsExpansionAsPrinted) rfl ?_ periodSample 1 ?_ ?_ ?_ hr
  · intro j hj
    simp [rubi06_07_09Rule088TwoSechsExpansionAsPrinted, rubi06_07_09Rule088TwoSechsExpansion] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    simp [rubi06_07_09Rule088TwoSechsExpansionAsPrinted, rubi06_07_09Rule088TwoSechsExpansion] at hc
    rcases hc with rfl | rfl <;> period_sample [Expr.closed]
  · have h1 : Complex.cosh 1 ≠ 0 := by rw [← Complex.ofReal_one, ← Complex.ofReal_cosh]; exact_mod_cast (Real.cosh_pos 1).ne'
    have hc : Continuous (fun z : ℂ => Complex.cosh z) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (eventually_ne_nhds h1)] with z hz
    have hz' : Complex.cosh (imaginaryPeriod + z) ≠ 0 := by
      rw [Complex.cosh_add, cosh_imaginaryPeriod, sinh_imaginaryPeriod]
      simpa using hz
    period_sample [rubi06_07_09Rule088TwoSechsExpansionAsPrinted, rubi06_07_09Rule088TwoSechsExpansion, hz, hz']
  · intro Φ
    period_sample [rubi06_07_09Rule088TwoSechsExpansionAsPrinted, rubi06_07_09Rule088TwoSechsExpansion]

/-- The written intercept determinant need only be nonzero. -/
def rubi06_07_09Rule089TwoCschsExpansionAsPrinted : CalculusRule :=
  { rubi06_07_09Rule089TwoCschsExpansion with
    id := "integration.rubi06_07_09Rule089TwoCschsExpansionAsPrinted"
    legacyId := none
    conditions := [rubi06_07_09Rule089TwoCschsExpansion.conditions[0],
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

def rubi06_07_09Rule089TwoCschsExpansionAsPrinted.heads : List HeadSemantics := []

/-- The two affine arguments differ by `π i`, a zero of the written sinh divisor. -/
theorem rubi06_07_09Rule089TwoCschsExpansionAsPrinted_not_holds_complex :
    ¬ rubi06_07_09Rule089TwoCschsExpansionAsPrinted.HoldsForAllExponentsWithHeads rubi06_07_09Rule089TwoCschsExpansionAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := (h.2 E hE).2.2
  change rubi06_07_09Rule089TwoCschsExpansionAsPrinted.HoldsOnDomain _ _ _ _ rubi06_07_09Rule089TwoCschsExpansionAsPrinted.body at hr
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi06_07_09Rule089TwoCschsExpansionAsPrinted) rfl ?_ periodSample 1 ?_ ?_ ?_ hr
  · intro j hj
    simp [rubi06_07_09Rule089TwoCschsExpansionAsPrinted, rubi06_07_09Rule089TwoCschsExpansion] at hj
    rcases hj with rfl | rfl <;> rfl
  · intro c hc
    simp [rubi06_07_09Rule089TwoCschsExpansionAsPrinted, rubi06_07_09Rule089TwoCschsExpansion] at hc
    rcases hc with rfl | rfl <;> period_sample [Expr.closed]
  · have h1 : Complex.sinh 1 ≠ 0 := by rw [← Complex.ofReal_one, ← Complex.ofReal_sinh]; exact_mod_cast (Real.sinh_pos_iff.2 (show (0 : ℝ) < 1 by norm_num)).ne'
    have hc : Continuous (fun z : ℂ => Complex.sinh z) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (eventually_ne_nhds h1)] with z hz
    have hz' : Complex.sinh (imaginaryPeriod + z) ≠ 0 := by
      rw [Complex.sinh_add, cosh_imaginaryPeriod, sinh_imaginaryPeriod]
      simpa using hz
    period_sample [rubi06_07_09Rule089TwoCschsExpansionAsPrinted, rubi06_07_09Rule089TwoCschsExpansion, hz, hz']
  · intro Φ
    period_sample [rubi06_07_09Rule089TwoCschsExpansionAsPrinted, rubi06_07_09Rule089TwoCschsExpansion]

end OSR.Rubi
