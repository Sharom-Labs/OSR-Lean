module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_01.StatedRules002To018
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The printed cubic normalization at zero constant coefficient -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The release discriminant and integer order permit a pure cubic. -/
def rubi01_03_01Rule002CubicPowerRewritingAsPrinted : CalculusRule :=
  { rubi01_03_01Rule002CubicPowerRewriting with
    id := "integration.rubi01_03_01Rule002CubicPowerRewritingAsPrinted"
    legacyId := none
    conditions := rubi01_03_01Rule002CubicPowerRewriting.conditions.take 2 }

private def pureCubicSample {K : Type} [Zero K] [One K] (s : String) : K :=
  if s = "d" ∨ s = "p" then 1 else 0

local macro "cubic_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, pureCubicSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff, Real.rpow_one,
    Real.rpow_two, Real.rpow_neg_one, Real.rpow_ofNat, assignmentWithIntegralValues])

local macro "cubic_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, pureCubicSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
    Expr.varList, Expr.closed, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Function.update,
    intValue?_eq_some_iff, Complex.cpow_one, Complex.cpow_neg_one, Complex.cpow_ofNat, PrincipalDomain.complex,
    assignmentWithIntegralValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles])

/-- At `a=b=0`, `d=p=1`, the source is `x³` but the normalization divides by zero. -/
theorem rubi01_03_01Rule002CubicPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_03_01Rule002CubicPowerRewritingAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_03_01Rule002CubicPowerRewritingAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ pureCubicSample (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp only [r, rubi01_03_01Rule002CubicPowerRewritingAsPrinted, rubi01_03_01Rule002CubicPowerRewriting,
      List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i; rfl
  · intro i hi
    simp only [r, rubi01_03_01Rule002CubicPowerRewritingAsPrinted, rubi01_03_01Rule002CubicPowerRewriting,
      List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> cubic_real [and_true]
  · filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw
    have h1 : ∃ k : ℤ, (1 : ℝ) = ↑k := ⟨1, by norm_num⟩
    have h3 : ∃ k : ℤ, (3 : ℝ) = ↑k ∧ (k < 0 → w ≠ 0) := ⟨3, by norm_num⟩
    cubic_real [r, rubi01_03_01Rule002CubicPowerRewritingAsPrinted, rubi01_03_01Rule002CubicPowerRewriting, h1, h3, hw]
  · intro Φ
    cubic_real [r, rubi01_03_01Rule002CubicPowerRewritingAsPrinted, rubi01_03_01Rule002CubicPowerRewriting]

/-- The written normalization still divides by zero over the complexes. -/
theorem rubi01_03_01Rule002CubicPowerRewritingAsPrinted_not_holds_complex :
    ¬ rubi01_03_01Rule002CubicPowerRewritingAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_03_01Rule002CubicPowerRewritingAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ pureCubicSample (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp only [r, rubi01_03_01Rule002CubicPowerRewritingAsPrinted, rubi01_03_01Rule002CubicPowerRewriting,
      List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i; rfl
  · intro i hi
    simp only [r, rubi01_03_01Rule002CubicPowerRewritingAsPrinted, rubi01_03_01Rule002CubicPowerRewriting,
      List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> cubic_complex [and_true]
  · filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw
    have h3 : ∃ k : ℤ, (3 : ℂ) = ↑k ∧ (k < 0 → w ≠ 0) := ⟨3, by norm_num⟩
    cubic_complex [r, rubi01_03_01Rule002CubicPowerRewritingAsPrinted, rubi01_03_01Rule002CubicPowerRewriting, hw, h3]
    exact Or.inr ⟨1, by norm_num⟩

  · intro Φ
    cubic_complex [r, rubi01_03_01Rule002CubicPowerRewritingAsPrinted, rubi01_03_01Rule002CubicPowerRewriting]

end OSR.Rubi
