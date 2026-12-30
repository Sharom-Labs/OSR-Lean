module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_03.StatedRules001To016
import OSR.Toolkit.UndefinedSubstitutionResult

@[expose] public section

/-! # The written square-root logarithm substitution at zero denominator offset -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The two printed identities do not exclude a zero denominator offset. -/
def rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted : CalculusRule :=
  { rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution with
    id := "integration.rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted"
    legacyId := none
    conditions := rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.conditions.take 2 }

private def zeroOffsetSample {K : Type} [Zero K] [One K] (s : String) : K :=
  if s = "A" ∨ s = "b" ∨ s = "d" ∨ s = "f" then 0 else 1

local macro "zero_offset_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, zeroOffsetSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    PowerExtension.real, Function.update, intValue?_eq_some_iff, Real.rpow_one, Real.rpow_two, Real.rpow_neg_one,
    assignmentWithSubstitutedIntegralValuesWithPowers, rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted, rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution])

local macro "zero_offset_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, zeroOffsetSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
    Expr.varList, Expr.closed, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Function.update,
    intValue?_eq_some_iff, Complex.cpow_one, Complex.cpow_neg_one, Complex.cpow_ofNat, PrincipalDomain.complex,
    assignmentWithSubstitutedIntegralValuesWithPowers, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted, rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution])

/-- Both radicals are `√x` in the sample, but the prefactor divides by `C f = 0`. -/
theorem rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted_not_holds_real :
    ¬ rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted
  refine not_holdsOnDomain_of_substitution_result_undefined (r := r) rfl ?_ zeroOffsetSample (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp only [r, rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted, rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i; rfl
  · intro i hi
    simp only [r, rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted, rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> zero_offset_real [r]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with w hw
    have hs := (Real.sqrt_pos.2 hw).ne'
    have hi (u : ℝ) : ∃ k : ℤ, (2 : ℝ) = ↑k ∧ (k < 0 → u ≠ 0) := ⟨2, by norm_num⟩
    zero_offset_real [r, hw.le, hw.ne', hs, hi]
  · intro Φ
    zero_offset_real [r]

/-- Both radicals are `√x` in the sample, but the prefactor divides by `C f = 0`. -/
theorem rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted
  refine not_holdsOnDomain_of_substitution_result_undefined (r := r) rfl ?_ zeroOffsetSample (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp only [r, rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted, rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i; rfl
  · intro i hi
    simp only [r, rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted, rubi03_02_03Rule016PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> zero_offset_complex [r]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show (1 : ℂ) ∈ Complex.slitPlane by simp)] with w hw
    have hn := Complex.slitPlane_ne_zero hw
    have hs : ComplexFunctions.sqrt w ≠ 0 := by simp [ComplexFunctions.sqrt, hn]
    have hi (u : ℂ) : ∃ k : ℤ, (2 : ℂ) = ↑k ∧ (k < 0 → u ≠ 0) := ⟨2, by norm_num⟩
    have hneg (u : ℂ) (hu : u ≠ 0) : ∃ k : ℤ, (-1 : ℂ) = ↑k ∧ (k < 0 → u ≠ 0) := ⟨-1, by norm_num [hu]⟩
    zero_offset_complex [r, hw, hn, hs, hi, hneg]
  · intro Φ
    zero_offset_complex [r]

end OSR.Rubi
