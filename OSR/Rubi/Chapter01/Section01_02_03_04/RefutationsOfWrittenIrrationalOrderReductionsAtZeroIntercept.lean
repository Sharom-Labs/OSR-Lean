module

public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsOfWeightedReductionsUnderIrrationalOrderSelectors
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The zero-intercept obstruction in §1.2.3.4 #91 and #92

The counterexample uses `n=√2`, `n2=2n`, `p=-2`, `a=0`, and
all other coefficients one. Both source expressions are regular
around `x=1`. The original displayed denominators contain `a`;
these are not counterexamples at rational `n`, which the written
selector already excludes.
-/

namespace OSR.Rubi.WrittenIrrationalOrderReductionsAtZeroIntercept

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology
open OSR.Rubi.WeightedReductionsUnderIrrationalOrderSelectors

noncomputable abbrev n : ℝ := Real.sqrt 2

private def sample {K : Type*} [Field K] (N A : K) (k : String) : K :=
  if k = "n" then N else if k = "n2" then 2*N else if k = "a" then A else if k = "p" then -2 else 1

private theorem irr_real : ¬ ∃ q : ℚ, n = (q : ℝ) := by
  rintro ⟨q, hq⟩
  exact irrational_sqrt_two ⟨q, hq.symm⟩

private theorem irr_complex : ¬ ∃ q : ℚ, (n : ℂ) = (q : ℂ) := by
  rintro ⟨q, hq⟩
  exact irr_real ⟨q, by simpa using congrArg Complex.re hq⟩

local macro "read_irr_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  real_defined [$ts,*, asPrinted, original, r91, r92,
    rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction,
    rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction, sample, twice, discr, irr, ord, v, z, m, s,
    Function.update, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, Real.rpow_intCast,
    intValue?_eq_some_iff, Expr.closed, assignmentWithIntegralValues, List.lookup])

local macro "read_irr_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  norm_num [$ts,*, *, asPrinted, original, r91, r92,
    rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction,
    rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction, sample, twice, discr, irr, ord, v, z, m, s,
    Function.update, FieldInterpretation.complex, PowerExtension.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.cpow_intCast,
    Complex.cpow_natCast, Complex.cpow_neg_one, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.closed, intValue?_eq_some_iff,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
    PrincipalDomain.complex, assignmentWithIntegralValues, evalWithPowers, List.lookup])

private theorem complex_near : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane ∧
    x ^ (2*(n : ℂ)) ∈ Complex.slitPlane ∧ x ^ (n : ℂ)+x ^ (2*(n : ℂ)) ∈ Complex.slitPlane := by
  have h1 : (1 : ℂ) ∈ Complex.slitPlane := by norm_num [Complex.mem_slitPlane_iff]
  have hn := continuousAt_cpow_const (b := (n : ℂ)) h1
  have hn2 := continuousAt_cpow_const (b := 2*(n : ℂ)) h1
  have h0 : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds h1
  refine h0.and (Filter.Eventually.and ?_ ?_)
  · exact hn2.eventually (Complex.isOpen_slitPlane.mem_nhds (by simpa using h1))
  · exact (hn.add hn2).eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))

theorem as_printed_not_holds_real (tri : Bool) : ¬ (asPrinted tri).HoldsForAllExponentsWithHeads [] .real := by
  cases tri <;> intro h
  all_goals
    have hOn := (h.2 (HeadInterpretation.none : HeadInterpretation ℝ) (by simp [HeadInterpretation.Admits]))
    first
    | refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted false) rfl ?_ (sample n 0) 1 ?_ ?_ ?_ hOn
    | refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted true) rfl ?_ (sample n 0) 1 ?_ ?_ ?_ hOn
  all_goals first
  | (intro i hi; simp [asPrinted, original, r91, r92, rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction, rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction] at hi; subst i; rfl)
  | (have hi : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by norm_num⟩; read_irr_real [irr_real, hi]; done)
  | (filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
     change 0 < x at hx
     have h1 : 0 < x ^ n := Real.rpow_pos_of_pos hx _
     have h2 : 0 < x ^ (2*n) := Real.rpow_pos_of_pos hx _
     have h3 : 0 < x ^ n+x ^ (2*n) := add_pos h1 h2
     read_irr_real [hx, h1, h2, h3]; done)
  | (intro Φ; read_irr_real []; done)

theorem as_printed_not_holds_complex (tri : Bool) : ¬ (asPrinted tri).HoldsForAllExponentsWithHeads [] .complex := by
  cases tri <;> intro h
  all_goals
    have hOn := (h.2 (HeadInterpretation.none : HeadInterpretation ℂ) (by simp [HeadInterpretation.Admits])).2.2
    first
    | refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted false) rfl ?_ (sample (n : ℂ) 0) 1 ?_ ?_ ?_ hOn
    | refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted true) rfl ?_ (sample (n : ℂ) 0) 1 ?_ ?_ ?_ hOn
  all_goals first
  | (intro i hi; simp [asPrinted, original, r91, r92, rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction, rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction] at hi; subst i; rfl)
  | (have hi : ∃ k : ℤ, (-1 : ℂ) = k := ⟨-1, by norm_num⟩; read_irr_complex [irr_complex, hi]; done)
  | (filter_upwards [complex_near] with x hx
     obtain ⟨h1, h2, h3⟩ := hx
     have h1' := Complex.slitPlane_ne_zero h1
     have h2' := Complex.slitPlane_ne_zero h2
     have h3' := Complex.slitPlane_ne_zero h3
     have hxcut := (Complex.mem_slitPlane_iff).1 h1
     have hp : ∃ k : ℤ, (-2 : ℂ) = k := ⟨-2, by norm_num⟩
     read_irr_complex [h1', h2', h3', hxcut, hp])
  | (intro Φ; read_irr_complex []; done)

/-- Both widened selectors admit `n = √2`, `p = -2` and all coefficients one. -/
theorem printed_selector_has_real_instance (tri : Bool) :
    let r := printedWithNonzeroIntercept tri
    ∃ env : String → ℝ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  refine ⟨sample n 1, ?_, ?_⟩
  · have hi : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by norm_num⟩
    cases tri <;> read_irr_real [printedWithNonzeroIntercept, intercept, irr_real, hi] <;> done
  · cases tri <;> read_irr_real [printedWithNonzeroIntercept, Real.one_rpow] <;> done

/-- The same instance lies off the principal cuts over `ℂ`. -/
theorem printed_selector_has_complex_instance (tri : Bool) :
    let r := printedWithNonzeroIntercept tri
    ∃ env : String → ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex
        PowerExtension.complex .complex env c) ∧
      HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex r.varyingVariables env r.body := by
  refine ⟨sample (n : ℂ) 1, ?_, ?_⟩
  · have hi : ∃ k : ℤ, (-1 : ℂ) = k := ⟨-1, by norm_num⟩
    cases tri <;> read_irr_complex [printedWithNonzeroIntercept, intercept, irr_complex, hi] <;> done
  · have hp : ∃ k : ℤ, (-2 : ℂ) = k := ⟨-2, by norm_num⟩
    cases tri <;> read_irr_complex [printedWithNonzeroIntercept, Complex.one_cpow, hp] <;> done

end OSR.Rubi.WrittenIrrationalOrderReductionsAtZeroIntercept

namespace OSR.Rubi

open OSR.Calculus WeightedReductionsUnderIrrationalOrderSelectors WrittenIrrationalOrderReductionsAtZeroIntercept

/-- The release's trinomial reduction has an unguarded intercept divisor. -/
def rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionAsPrinted : OSR.Calculus.CalculusRule := asPrinted true

def rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionAsPrinted.heads : List OSR.HeadSemantics := []

/-- With `n=√2`, `p=-2`, `a=0`, and the other coefficients one, the source is
regular at `x=1` but the literal intercept divisor is zero. -/
theorem rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionAsPrinted.heads .real := as_printed_not_holds_real true

/-- With `n=√2`, `p=-2`, `a=0`, and the other coefficients one, the source is
regular at `x=1` but the literal intercept divisor is zero. -/
theorem rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionAsPrinted.heads .complex := as_printed_not_holds_complex true

/-- The release's binomial reduction has the same unguarded divisor. -/
def rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionAsPrinted : OSR.Calculus.CalculusRule := asPrinted false

def rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionAsPrinted.heads : List OSR.HeadSemantics := []

/-- With `n=√2`, `p=-2`, `a=0`, and the other coefficients one, the source is
regular at `x=1` but the literal intercept divisor is zero. -/
theorem rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionAsPrinted.heads .real := as_printed_not_holds_real false

/-- With `n=√2`, `p=-2`, `a=0`, and the other coefficients one, the source is
regular at `x=1` but the literal intercept divisor is zero. -/
theorem rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionAsPrinted.heads .complex := as_printed_not_holds_complex false

end OSR.Rubi
