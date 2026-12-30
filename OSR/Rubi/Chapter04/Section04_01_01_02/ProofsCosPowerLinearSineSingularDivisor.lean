module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! # Singular written divisors in the linear sine reduction -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def sample {K : Type} [Ring K] (v : String) : K :=
  if v = "e" then 0 else if v = "p" then -1 else 1

local macro "defined_at_sample" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, sample, ConditionHoldsWithPowers, DefinedWithPowers, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, Function.update, evalWithPowers, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, Expr.closed,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex, assignmentWithIntegralValues,
    FieldInterpretation.real, FieldInterpretation.complex, PowerExtension.real, PowerExtension.complex,
    Real.rpow_neg_one, Real.rpow_two, Complex.cpow_neg_one, Complex.cpow_two])
/-- The reduction with the Rubi order and coefficient selectors. -/
def rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted : CalculusRule :=
  { rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction with
    id := "integration.rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted"
    legacyId := none
    conditions := [.or (.int (.app2 .mul (.int 2) (.var "p")))
      (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0))] }

/-- At the regular source point `x=0`, `p=-1` makes the written divisor vanish. -/
theorem rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted_not_holds_real : ¬ rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted) rfl ?_ sample (0 : ℝ) ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  · intro c hc
    simp only [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl ;
      defined_at_sample [show ∃ j : ℤ, (-2 : ℝ) = ↑j from ⟨-2, by norm_num⟩]
  · have hc : ∀ᶠ x in 𝓝 (0 : ℝ), Real.cos x ≠ 0 := Real.continuous_cos.continuousAt.eventually_ne (by simp)
    filter_upwards [hc] with x hx
    defined_at_sample [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction, hx,
      show ∃ j : ℤ, (-1 : ℝ) = ↑j from ⟨-1, by norm_num⟩]
  · intro Φ
    defined_at_sample [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction]

/-- At the regular source point `x=0`, `p=-1` makes the written divisor vanish. -/
theorem rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted_not_holds_complex : ¬ rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted) rfl ?_ sample (0 : ℂ) ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  · intro c hc
    simp only [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl ;
      defined_at_sample [show ∃ j : ℤ, (-2 : ℂ) = ↑j from ⟨-2, by norm_num⟩]
  · have hc : ∀ᶠ x in 𝓝 (0 : ℂ), Complex.cos x ≠ 0 := Complex.continuous_cos.continuousAt.eventually_ne (by simp)
    filter_upwards [hc] with x hx
    defined_at_sample [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction, hx,
      show ∃ j : ℤ, (-1 : ℂ) = ↑j from ⟨-1, by norm_num⟩]
  · intro Φ
    defined_at_sample [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction]

/-- For `f=0` the source is constant, even though the printed divisor vanishes. -/
def rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase : CalculusRule := { rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted with
  id := "integration.rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase"
  legacyId := none
  shape := .antideriv
  conditions := rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted.conditions ++ [.eq (.var "f") (.int 0)]
  result := .app2 .mul (.var "x") rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted.body
  integrals := [] }

/-- Multiplying the constant source by `x` integrates the case `f=0` wherever it has a value. -/
theorem rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase_holds_real : rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase.HoldsForAllExponents .real := by
  apply holds_constant_body_primitive (r := rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase) rfl
  · intro env t hD
    simpa [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction, HasValueOffCuts, DefinedWithPowers,
      evalWithPowers, Function.update, FieldInterpretation.real] using hD
  · intro env hc v t
    have z := hc (.eq (.var "f") (.int 0)) (by simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase])
    have hz : env "f" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers,
        HasValueOffCuts, evalWithPowers] using z
    simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction, evalWithPowers, Function.update, FieldInterpretation.real, hz]
  · intro env t
    rfl

/-- Multiplying the constant source by `x` integrates the case `f=0` wherever it has a value. -/
theorem rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase_holds_complex : rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase) rfl
  · intro env t hD
    simpa [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction, HasValueOffCuts, DefinedWithPowers,
      evalWithPowers, Function.update, FieldInterpretation.complex] using hD
  · intro env hc v t
    have z := hc (.eq (.var "f") (.int 0)) (by simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase])
    have hz : env "f" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers,
        HasValueOffCuts, evalWithPowers] using z
    simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionConstantPhase, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionAsPrinted, rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction, evalWithPowers, Function.update, FieldInterpretation.complex, hz]
  · intro env t
    rfl

end OSR.Rubi
