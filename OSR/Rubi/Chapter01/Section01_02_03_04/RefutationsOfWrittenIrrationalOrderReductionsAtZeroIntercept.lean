module

public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsOfWeightedReductionsUnderIrrationalOrderSelectors
public import OSR.Toolkit.VariantCoverage
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult
import OSR.Toolkit.WithoutHeads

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
  · exact hn2.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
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

/-! Split only the affine weight in the monomial coordinate. The two
resulting integrals have monomial weights but keep the original powered
base. This does not invert the trinomial intercept or change either
variable order, even when that intercept is zero. -/

abbrev monomialCoordinate := Expr.pow (v "x") (v "n")
abbrev monomialWeight := Expr.pow (m (v "f") (v "x")) (v "m")
abbrev affineWeight := s (v "d") (m (v "e") monomialCoordinate)
abbrev tailBase (tri : Bool) := s (if tri then s (v "a") (m (v "b") monomialCoordinate) else v "a")
  (m (v "c") (.pow (v "x") (v "n2")))
abbrev tailPower (tri : Bool) := Expr.pow (tailBase tri) (v "p")
abbrev splittingResult := s (m (v "d") (v "I1")) (m (v "e") (v "I2"))
abbrev splittingIntegrals (tri : Bool) :=
  [("I1", m monomialWeight (tailPower tri)),
   ("I2", m (m monomialWeight monomialCoordinate) (tailPower tri))]

def splitting (tri : Bool) : CalculusRule :=
  { asPrinted tri with
    id := (original tri).id ++ "ByAffineWeightSplitting"
    result := splittingResult
    integrals := splittingIntegrals tri }

private theorem split_holds {K : Type} [NontriviallyNormedField K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (tri : Bool) :
    ReductionHoldsForAllExponents I P "x" (asPrinted tri).conditions
      (m (m monomialWeight affineWeight) (tailPower tri))
      splittingResult (splittingIntegrals tri) := by
  refine L.reductionHolds_of_linear_combination rfl fun env _ t ht => ?_
  obtain ⟨⟨hW, ⟨_, _, hX⟩⟩, hQ⟩ := ht
  refine ⟨⟨⟨hW, hQ⟩, ⟨⟨hW, hX⟩, hQ⟩, trivial⟩,
    ⟨⟨trivial, trivial⟩, trivial, trivial⟩, ?_⟩
  simp [splittingIntegrals, splittingResult, assignmentWithIntegrals, exprValue, Function.update]
  ring

theorem splitting_holds_real (tri : Bool) : (splitting tri).HoldsForAllExponents .real := by
  cases tri
  · exact split_holds InterpretationLaws.real false
  · exact split_holds InterpretationLaws.real true

theorem splitting_holds_complex (tri : Bool) : (splitting tri).HoldsForAllExponents .complex := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts (by cases tri <;> decide)
  cases tri
  · exact split_holds InterpretationLaws.complex false
  · exact split_holds InterpretationLaws.complex true

private theorem sample_real (tri : Bool) : (CoverageReading.real .none).SourceAt (asPrinted tri) (sample n 0) 1 := by
  constructor
  · have hi : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by norm_num⟩
    cases tri <;> read_irr_real [CoverageReading.real, irr_real, hi]
  · filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
    change 0 < x at hx
    have h1 : 0 < x ^ n := Real.rpow_pos_of_pos hx _
    have h2 : 0 < x ^ (2*n) := Real.rpow_pos_of_pos hx _
    have h3 : 0 < x ^ n+x ^ (2*n) := add_pos h1 h2
    cases tri <;> read_irr_real [CoverageReading.real, hx, h1, h2, h3]

private theorem sample_complex (tri : Bool) :
    (CoverageReading.complex .none).SourceAt (asPrinted tri) (sample (n : ℂ) 0) 1 := by
  constructor
  · have hi : ∃ k : ℤ, (-1 : ℂ) = k := ⟨-1, by norm_num⟩
    cases tri <;> read_irr_complex [CoverageReading.complex, irr_complex, hi]
  · filter_upwards [complex_near] with x hx
    obtain ⟨h1, h2, h3⟩ := hx
    have h1' := Complex.slitPlane_ne_zero h1
    have h2' := Complex.slitPlane_ne_zero h2
    have h3' := Complex.slitPlane_ne_zero h3
    have hxcut := (Complex.mem_slitPlane_iff).1 h1
    have hp : ∃ k : ℤ, (-2 : ℂ) = k := ⟨-2, by norm_num⟩
    cases tri <;> read_irr_complex [CoverageReading.complex, h1', h2', h3', hxcut, hp]

theorem splitting_covers_real (tri : Bool) : (asPrinted tri).CoveredByVariants [] [splitting tri] .real := by
  refine ⟨by simp, ?_, ⟨.none, sample n 0, 1, by simp [HeadInterpretation.Admits], sample_real tri⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    refine ⟨splitting tri, by simp, h.1, ?_⟩
    cases tri <;> exact h.2

theorem splitting_covers_complex (tri : Bool) : (asPrinted tri).CoveredByVariants [] [splitting tri] .complex := by
  refine ⟨by simp, ?_, ⟨.none, sample (n : ℂ) 0, 1, by simp [HeadInterpretation.Admits], sample_complex tri⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    refine ⟨splitting tri, by simp, h.1, ?_⟩
    cases tri <;> exact h.2

end OSR.Rubi.WrittenIrrationalOrderReductionsAtZeroIntercept

namespace OSR.Rubi

open OSR.Toolkit OSR.FractionalPower OSR.Calculus WeightedReductionsUnderIrrationalOrderSelectors WrittenIrrationalOrderReductionsAtZeroIntercept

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

/-- Expand the affine weight, without extracting a factor from the powered base. -/
def rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionByAffineWeightSplitting : CalculusRule :=
  { splitting true with
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:91"
    conditions := rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionAsPrinted.conditions
    result := splittingResult
    integrals := splittingIntegrals true }

def rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionByAffineWeightSplitting.heads : List OSR.HeadSemantics := []

theorem rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionByAffineWeightSplitting_holds_real :
    rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionByAffineWeightSplitting.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionByAffineWeightSplitting.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) (splitting_holds_real true)

theorem rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionAsPrinted_covered_by_variants_real :
    rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionAsPrinted.CoveredByVariants [] [rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionByAffineWeightSplitting] .real :=
  splitting_covers_real true

theorem rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionByAffineWeightSplitting_holds_complex :
    rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionByAffineWeightSplitting.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionByAffineWeightSplitting.heads .complex :=
  .of_off_all_cuts (by decide) <| holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) <|
    holdsOffAllCuts_of_holdsForAllExponents (by decide) (splitting_holds_complex true)

theorem rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionAsPrinted.CoveredByVariants [] [rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionByAffineWeightSplitting] .complex :=
  splitting_covers_complex true

/-- Expand the affine weight, without extracting a factor from the powered base. -/
def rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionByAffineWeightSplitting : CalculusRule :=
  { splitting false with
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:92"
    conditions := rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionAsPrinted.conditions
    result := splittingResult
    integrals := splittingIntegrals false }

def rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionByAffineWeightSplitting.heads : List OSR.HeadSemantics := []

theorem rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionByAffineWeightSplitting_holds_real :
    rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionByAffineWeightSplitting.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionByAffineWeightSplitting.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) (splitting_holds_real false)

theorem rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionAsPrinted_covered_by_variants_real :
    rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionAsPrinted.CoveredByVariants [] [rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionByAffineWeightSplitting] .real :=
  splitting_covers_real false

theorem rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionByAffineWeightSplitting_holds_complex :
    rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionByAffineWeightSplitting.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionByAffineWeightSplitting.heads .complex :=
  .of_off_all_cuts (by decide) <| holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) <|
    holdsOffAllCuts_of_holdsForAllExponents (by decide) (splitting_holds_complex false)

theorem rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionAsPrinted.CoveredByVariants [] [rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionByAffineWeightSplitting] .complex :=
  splitting_covers_complex false

end OSR.Rubi
