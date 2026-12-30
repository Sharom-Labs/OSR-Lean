module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_01.StatedRules001To036
import OSR.Rubi.Chapter07.Section07_05_01.ProofsWithPrincipalValuesByRotation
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
def rubi07_05_01Rule011LinearInArcsechOverLinearReductionAsPrinted : CalculusRule :=
  { rubi07_05_01Rule011LinearInArcsechOverLinearReduction with
    id := "integration.rubi07_05_01Rule011LinearInArcsechOverLinearReductionAsPrinted"
    legacyId := none
    conditions := []
    offCutComplex := [] }

noncomputable def rubi07_05_01Rule011LinearInArcsechOverLinearReductionAsPrinted.heads : List HeadSemantics := rubi07_05_01Rule011LinearInArcsechOverLinearReduction.heads

/-- With unit remaining parameters and `d=0`, a regular source point has no written result. -/
theorem rubi07_05_01Rule011LinearInArcsechOverLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi07_05_01Rule011LinearInArcsechOverLinearReductionAsPrinted.HoldsForAllExponentsWithHeads rubi07_05_01Rule011LinearInArcsechOverLinearReductionAsPrinted.heads .complex := by
  refine not_holds_complex_reduction_with_undefined_result (r := rubi07_05_01Rule011LinearInArcsechOverLinearReductionAsPrinted) rfl rfl rfl rfl ?_ ?_ inverseSecantZeroIntercept (1 / 2) ?_ ?_
  · simp [rubi07_05_01Rule011LinearInArcsechOverLinearReductionAsPrinted.heads, rubi07_05_01Rule011LinearInArcsechOverLinearReduction.heads, AllHeadsHaveMeaning]
  · intro i hi
    simp only [rubi07_05_01Rule011LinearInArcsechOverLinearReductionAsPrinted, rubi07_05_01Rule011LinearInArcsechOverLinearReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · intro E
    have hc : ContinuousAt (fun w : ℂ => w⁻¹ - 1) (1 / 2) := by
      have hi := (continuousAt_id (x := (1 / 2 : ℂ))).inv₀ (by norm_num)
      exact hi.sub continuousAt_const
    have hslit : (1 / 2 : ℂ)⁻¹ - 1 ∈ Complex.slitPlane := by
      norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pow_two, div_eq_mul_inv]
    filter_upwards [hc.eventually (Complex.isOpen_slitPlane.mem_nhds hslit),
      eventually_ne_nhds (show (1 / 2 : ℂ) ≠ 0 by norm_num)] with w hw hne
    have hn : ∃ k : ℤ, (-1 : ℂ) = ↑k ∧ (k < 0 → w ≠ 0) := ⟨-1, by norm_num [hne]⟩
    principal_defined [rubi07_05_01Rule011LinearInArcsechOverLinearReductionAsPrinted, rubi07_05_01Rule011LinearInArcsechOverLinearReduction, inverseSecantZeroIntercept, hne, hw, hn]
    exact Complex.mem_slitPlane_iff.2 hw

  · intro E Φ
    principal_defined [rubi07_05_01Rule011LinearInArcsechOverLinearReductionAsPrinted, rubi07_05_01Rule011LinearInArcsechOverLinearReduction, inverseSecantZeroIntercept, assignmentWithIntegralValues]

/-- Over ℂ the definedness of the constant discriminant root is automatic. -/
def rubi07_05_01Rule011LinearInArcsechOverLinearReductionWithoutRedundantRootTest : CalculusRule :=
  { rubi07_05_01Rule011LinearInArcsechOverLinearReduction with
    id := "integration.rubi07_05_01Rule011LinearInArcsechOverLinearReductionWithoutRedundantRootTest"
    legacyId := none
    conditions := rubi07_05_01Rule011LinearInArcsechOverLinearReduction.conditions.dropLast }

noncomputable def rubi07_05_01Rule011LinearInArcsechOverLinearReductionWithoutRedundantRootTest.heads : List HeadSemantics := rubi07_05_01Rule011LinearInArcsechOverLinearReduction.heads

theorem rubi07_05_01Rule011LinearInArcsechOverLinearReductionWithoutRedundantRootTest_holds_complex :
    rubi07_05_01Rule011LinearInArcsechOverLinearReductionWithoutRedundantRootTest.HoldsForAllExponentsWithHeads rubi07_05_01Rule011LinearInArcsechOverLinearReductionWithoutRedundantRootTest.heads .complex := by
  refine holds_complex_reduction_of_implied_conditions rfl (fun E env hc q hq => ?_) rubi07_05_01Rule011LinearInArcsechOverLinearReduction_holds_complex
  have heq : rubi07_05_01Rule011LinearInArcsechOverLinearReduction.conditions = rubi07_05_01Rule011LinearInArcsechOverLinearReductionWithoutRedundantRootTest.conditions ++ [inverseSecantDiscriminantRoot] := rfl
  rw [heq, List.mem_append, List.mem_singleton] at hq
  rcases hq with hm | rfl
  · exact hc _ hm
  · exact inverseSecantDiscriminantRoot_holds E env

end OSR.Rubi
