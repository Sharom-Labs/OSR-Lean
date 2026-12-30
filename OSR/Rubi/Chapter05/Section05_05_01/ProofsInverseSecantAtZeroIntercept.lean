module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_01.StatedRules011To034AndUnreleasedRules031To036
import OSR.Rubi.Chapter05.Section05_05_01.ProofsWithPrincipalValuesByRotation
import OSR.Toolkit.InverseSecantDenominators

@[expose] public section

/-! # The denominator in the printed logarithm needs a nonzero intercept -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local macro "principal_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Function.update, intValue?_eq_some_iff,
    PowerExtension.complexWithHeads, PrincipalDomain.complex, Complex.cpow_neg_one,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles])

/-- The release selectors allow a zero intercept. -/
def rubi05_05_01Rule011LinearInArcsecOverLinearReductionAsPrinted : CalculusRule :=
  { rubi05_05_01Rule011LinearInArcsecOverLinearReduction with
    id := "integration.rubi05_05_01Rule011LinearInArcsecOverLinearReductionAsPrinted"
    legacyId := none
    conditions := []
    offCutComplex := [] }

noncomputable def rubi05_05_01Rule011LinearInArcsecOverLinearReductionAsPrinted.heads : List HeadSemantics := rubi05_05_01Rule011LinearInArcsecOverLinearReduction.heads

/-- With unit remaining parameters and `d=0`, a regular source point has no written result. -/
theorem rubi05_05_01Rule011LinearInArcsecOverLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi05_05_01Rule011LinearInArcsecOverLinearReductionAsPrinted.HoldsForAllExponentsWithHeads rubi05_05_01Rule011LinearInArcsecOverLinearReductionAsPrinted.heads .complex := by
  refine not_holds_complex_reduction_with_undefined_result (r := rubi05_05_01Rule011LinearInArcsecOverLinearReductionAsPrinted) rfl rfl rfl rfl ?_ ?_ inverseSecantZeroIntercept (2) ?_ ?_
  · simp [rubi05_05_01Rule011LinearInArcsecOverLinearReductionAsPrinted.heads, rubi05_05_01Rule011LinearInArcsecOverLinearReduction.heads, AllHeadsHaveMeaning, Heads.imaginaryUnit]
  · intro i hi
    simp only [rubi05_05_01Rule011LinearInArcsecOverLinearReductionAsPrinted, rubi05_05_01Rule011LinearInArcsecOverLinearReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · intro E
    have hc : ContinuousAt (fun w : ℂ => 1 - w⁻¹ ^ 2) (2) := by
      have hi := (continuousAt_id (x := (2 : ℂ))).inv₀ (by norm_num)
      exact continuousAt_const.sub (hi.pow 2)
    have hslit : 1 - (2 : ℂ)⁻¹ ^ 2 ∈ Complex.slitPlane := by
      norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pow_two, div_eq_mul_inv]
    filter_upwards [hc.eventually (Complex.isOpen_slitPlane.mem_nhds hslit),
      eventually_ne_nhds (show (2 : ℂ) ≠ 0 by norm_num)] with w hw hne
    have hn : ∃ k : ℤ, (-1 : ℂ) = ↑k ∧ (k < 0 → w ≠ 0) := ⟨-1, by norm_num [hne]⟩
    principal_defined [rubi05_05_01Rule011LinearInArcsecOverLinearReductionAsPrinted, rubi05_05_01Rule011LinearInArcsecOverLinearReduction, inverseSecantZeroIntercept, hne, hw, hn]
    simpa only [inv_pow, Complex.mem_slitPlane_iff] using hw
  · intro E Φ
    principal_defined [rubi05_05_01Rule011LinearInArcsecOverLinearReductionAsPrinted, rubi05_05_01Rule011LinearInArcsecOverLinearReduction, inverseSecantZeroIntercept, assignmentWithIntegralValues]

/-- Over ℂ the definedness of the constant discriminant root is automatic. -/
def rubi05_05_01Rule011LinearInArcsecOverLinearReductionWithoutRedundantRootTest : CalculusRule :=
  { rubi05_05_01Rule011LinearInArcsecOverLinearReduction with
    id := "integration.rubi05_05_01Rule011LinearInArcsecOverLinearReductionWithoutRedundantRootTest"
    legacyId := none
    conditions := rubi05_05_01Rule011LinearInArcsecOverLinearReduction.conditions.dropLast }

noncomputable def rubi05_05_01Rule011LinearInArcsecOverLinearReductionWithoutRedundantRootTest.heads : List HeadSemantics := rubi05_05_01Rule011LinearInArcsecOverLinearReduction.heads

theorem rubi05_05_01Rule011LinearInArcsecOverLinearReductionWithoutRedundantRootTest_holds_complex :
    rubi05_05_01Rule011LinearInArcsecOverLinearReductionWithoutRedundantRootTest.HoldsForAllExponentsWithHeads rubi05_05_01Rule011LinearInArcsecOverLinearReductionWithoutRedundantRootTest.heads .complex := by
  refine holds_complex_reduction_of_implied_conditions rfl (fun E env hc q hq => ?_) rubi05_05_01Rule011LinearInArcsecOverLinearReduction_holds_complex
  have heq : rubi05_05_01Rule011LinearInArcsecOverLinearReduction.conditions = rubi05_05_01Rule011LinearInArcsecOverLinearReductionWithoutRedundantRootTest.conditions ++ [inverseSecantDiscriminantRoot] := rfl
  rw [heq, List.mem_append, List.mem_singleton] at hq
  rcases hq with hm | rfl
  · exact hc _ hm
  · exact inverseSecantDiscriminantRoot_holds E env

/-- The release selectors allow a zero intercept. -/
def rubi05_05_01Rule012LinearInArccscOverLinearReductionAsPrinted : CalculusRule :=
  { rubi05_05_01Rule012LinearInArccscOverLinearReduction with
    id := "integration.rubi05_05_01Rule012LinearInArccscOverLinearReductionAsPrinted"
    legacyId := none
    conditions := []
    offCutComplex := [] }

noncomputable def rubi05_05_01Rule012LinearInArccscOverLinearReductionAsPrinted.heads : List HeadSemantics := rubi05_05_01Rule012LinearInArccscOverLinearReduction.heads

/-- With unit remaining parameters and `d=0`, a regular source point has no written result. -/
theorem rubi05_05_01Rule012LinearInArccscOverLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi05_05_01Rule012LinearInArccscOverLinearReductionAsPrinted.HoldsForAllExponentsWithHeads rubi05_05_01Rule012LinearInArccscOverLinearReductionAsPrinted.heads .complex := by
  refine not_holds_complex_reduction_with_undefined_result (r := rubi05_05_01Rule012LinearInArccscOverLinearReductionAsPrinted) rfl rfl rfl rfl ?_ ?_ inverseSecantZeroIntercept (2) ?_ ?_
  · simp [rubi05_05_01Rule012LinearInArccscOverLinearReductionAsPrinted.heads, rubi05_05_01Rule012LinearInArccscOverLinearReduction.heads, AllHeadsHaveMeaning, Heads.imaginaryUnit]
  · intro i hi
    simp only [rubi05_05_01Rule012LinearInArccscOverLinearReductionAsPrinted, rubi05_05_01Rule012LinearInArccscOverLinearReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · intro E
    have hc : ContinuousAt (fun w : ℂ => 1 - w⁻¹ ^ 2) (2) := by
      have hi := (continuousAt_id (x := (2 : ℂ))).inv₀ (by norm_num)
      exact continuousAt_const.sub (hi.pow 2)
    have hslit : 1 - (2 : ℂ)⁻¹ ^ 2 ∈ Complex.slitPlane := by
      norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pow_two, div_eq_mul_inv]
    filter_upwards [hc.eventually (Complex.isOpen_slitPlane.mem_nhds hslit),
      eventually_ne_nhds (show (2 : ℂ) ≠ 0 by norm_num)] with w hw hne
    have hn : ∃ k : ℤ, (-1 : ℂ) = ↑k ∧ (k < 0 → w ≠ 0) := ⟨-1, by norm_num [hne]⟩
    principal_defined [rubi05_05_01Rule012LinearInArccscOverLinearReductionAsPrinted, rubi05_05_01Rule012LinearInArccscOverLinearReduction, inverseSecantZeroIntercept, hne, hw, hn]
    simpa only [inv_pow, Complex.mem_slitPlane_iff] using hw
  · intro E Φ
    principal_defined [rubi05_05_01Rule012LinearInArccscOverLinearReductionAsPrinted, rubi05_05_01Rule012LinearInArccscOverLinearReduction, inverseSecantZeroIntercept, assignmentWithIntegralValues]

/-- Over ℂ the definedness of the constant discriminant root is automatic. -/
def rubi05_05_01Rule012LinearInArccscOverLinearReductionWithoutRedundantRootTest : CalculusRule :=
  { rubi05_05_01Rule012LinearInArccscOverLinearReduction with
    id := "integration.rubi05_05_01Rule012LinearInArccscOverLinearReductionWithoutRedundantRootTest"
    legacyId := none
    conditions := rubi05_05_01Rule012LinearInArccscOverLinearReduction.conditions.dropLast }

noncomputable def rubi05_05_01Rule012LinearInArccscOverLinearReductionWithoutRedundantRootTest.heads : List HeadSemantics := rubi05_05_01Rule012LinearInArccscOverLinearReduction.heads

theorem rubi05_05_01Rule012LinearInArccscOverLinearReductionWithoutRedundantRootTest_holds_complex :
    rubi05_05_01Rule012LinearInArccscOverLinearReductionWithoutRedundantRootTest.HoldsForAllExponentsWithHeads rubi05_05_01Rule012LinearInArccscOverLinearReductionWithoutRedundantRootTest.heads .complex := by
  refine holds_complex_reduction_of_implied_conditions rfl (fun E env hc q hq => ?_) rubi05_05_01Rule012LinearInArccscOverLinearReduction_holds_complex
  have heq : rubi05_05_01Rule012LinearInArccscOverLinearReduction.conditions = rubi05_05_01Rule012LinearInArccscOverLinearReductionWithoutRedundantRootTest.conditions ++ [inverseSecantDiscriminantRoot] := rfl
  rw [heq, List.mem_append, List.mem_singleton] at hq
  rcases hq with hm | rfl
  · exact hc _ hm
  · exact inverseSecantDiscriminantRoot_holds E env

end OSR.Rubi
