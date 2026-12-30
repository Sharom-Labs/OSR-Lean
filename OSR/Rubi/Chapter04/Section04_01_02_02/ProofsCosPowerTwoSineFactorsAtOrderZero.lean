module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To016WithPowersOfCosAndLinearInSin
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! # Singular written divisors in the two-factor sine reduction -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def sample {K : Type} [Ring K] (v : String) : K :=
  if v = "e" then 0 else if v = "m" then 2 else if v = "p" ∨ v = "d" ∨ v = "n" then -1 else 1

local macro "defined_at_sample" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, sample, ConditionHoldsWithPowers, DefinedWithPowers, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, Function.update, evalWithPowers, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, Expr.closed,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex, assignmentWithIntegralValues,
    FieldInterpretation.real, FieldInterpretation.complex, PowerExtension.real, PowerExtension.complex,
    Real.rpow_neg_one, Real.rpow_two, Complex.cpow_neg_one, Complex.cpow_two])

def sineReductionShiftedOrder (v : String) : Expr :=
  .app2 .add (.var v) (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1))))

def sineReductionTotalOrder : Expr := .app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")

def sineReductionFinalSelector : Expr := .app2 .add
  (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n"))
  (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))) (.var "p")) (.int 1))

/-- The reduction with the Rubi order and coefficient selectors. -/
def rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted : CalculusRule :=
  { rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction with
    id := "integration.rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted"
    legacyId := none
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
      .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .int (sineReductionShiftedOrder "m"), .gt (sineReductionShiftedOrder "m") (.int 0), .ge (.var "n") (.int (-1)),
      .or (.nint (sineReductionShiftedOrder "n")) (.or (.ge (.int 0) (sineReductionShiftedOrder "n")) (.ge (.var "n") (.var "m"))),
      .or (.nint sineReductionTotalOrder) (.or (.ge sineReductionTotalOrder (.int 0)) (.ge (.int 0) sineReductionFinalSelector))] }

/-- At the regular source point `x=0`, `m=2`, `n=p=-1` makes the written divisor vanish. -/
theorem rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted_not_holds_real : ¬ rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted) rfl ?_ sample (0 : ℝ) ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  · intro c hc
    simp only [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      defined_at_sample [sineReductionShiftedOrder, sineReductionTotalOrder, sineReductionFinalSelector, Complex.inv_def,
        show ∃ j : ℤ, (-2 : ℝ) = ↑j from ⟨-2, by norm_num⟩,
        show ∃ j : ℤ, (1 : ℝ) = ↑j from ⟨1, by norm_num⟩]
  · have hc : ∀ᶠ x in 𝓝 (0 : ℝ), Real.cos x ≠ 0 := Real.continuous_cos.continuousAt.eventually_ne (by simp)
    have hplus : ContinuousAt (fun x : ℝ => 1 + Real.sin x) 0 := by fun_prop
    have hminus : ContinuousAt (fun x : ℝ => 1 + -Real.sin x) 0 := by fun_prop
    have hp : ∀ᶠ x in 𝓝 (0 : ℝ), 1 + Real.sin x ≠ 0 := hplus.eventually_ne (by simp)
    have hm : ∀ᶠ x in 𝓝 (0 : ℝ), 1 + -Real.sin x ≠ 0 := hminus.eventually_ne (by simp)
    filter_upwards [hc, hp, hm] with x hx hp hm
    defined_at_sample [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted, rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction, hx, hp, hm,
      show ∃ j : ℤ, (2 : ℝ) = ↑j from ⟨2, by norm_num⟩,
      show ∃ j : ℤ, (-1 : ℝ) = ↑j from ⟨-1, by norm_num⟩]
  · intro Φ
    defined_at_sample [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted, rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction]

/-- At the regular source point `x=0`, `m=2`, `n=p=-1` makes the written divisor vanish. -/
theorem rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted_not_holds_complex : ¬ rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted) rfl ?_ sample (0 : ℂ) ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  · intro c hc
    simp only [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      defined_at_sample [sineReductionShiftedOrder, sineReductionTotalOrder, sineReductionFinalSelector, Complex.inv_def,
        show ∃ j : ℤ, (-2 : ℂ) = ↑j from ⟨-2, by norm_num⟩,
        show ∃ j : ℤ, (1 : ℂ) = ↑j from ⟨1, by norm_num⟩]
  · have hc : ∀ᶠ x in 𝓝 (0 : ℂ), Complex.cos x ≠ 0 := Complex.continuous_cos.continuousAt.eventually_ne (by simp)
    have hplus : ContinuousAt (fun x : ℂ => 1 + Complex.sin x) 0 := by fun_prop
    have hminus : ContinuousAt (fun x : ℂ => 1 + -Complex.sin x) 0 := by fun_prop
    have hp : ∀ᶠ x in 𝓝 (0 : ℂ), 1 + Complex.sin x ≠ 0 := hplus.eventually_ne (by simp)
    have hm : ∀ᶠ x in 𝓝 (0 : ℂ), 1 + -Complex.sin x ≠ 0 := hminus.eventually_ne (by simp)
    filter_upwards [hc, hp, hm] with x hx hp hm
    defined_at_sample [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted, rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction, hx, hp, hm,
      show ∃ j : ℤ, (2 : ℂ) = ↑j from ⟨2, by norm_num⟩,
      show ∃ j : ℤ, (-1 : ℂ) = ↑j from ⟨-1, by norm_num⟩]
  · intro Φ
    defined_at_sample [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted, rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction]

end OSR.Rubi
