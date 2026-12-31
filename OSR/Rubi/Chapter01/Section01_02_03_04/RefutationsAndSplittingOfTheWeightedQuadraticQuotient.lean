module

public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules065To103OfXPowerWithFurtherReductions
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.WeightedDegreeReductions
import Mathlib.Tactic.TypeStar

@[expose] public section

/-! # The unguarded quotient expansion in Rubi 1.2.3.4 #68

The written expansion divides by `d e`. Either coefficient may vanish on a
regular source neighborhood. Splitting the powered numerator instead gives
residuals of lower order with no new divisor or power base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample
open OSR.Toolkit OSR.Toolkit.BinomialOrderSplitting Filter Topology

abbrev weightedQuotientParent := rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansion

/-- The release selectors for the displayed quotient expansion. -/
def rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted : CalculusRule :=
  { weightedQuotientParent with
    id := weightedQuotientParent.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:68"
    provenance := OSR.Rubi.Stated.Common.releaseProvenance
      "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#68"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .int (.var "n"),
      .gt (.var "n") (.int 0), .gt (.var "p") (.int 0), .gt (.int 0) (.var "m")] }

/-- No additional heads occur in the release expansion. -/
def rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.heads : List HeadSemantics := []

abbrev weightedQuotientPrinted := rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted

private def sample {K : Type*} [Field K] (zero : String) (k : String) : K :=
  if k = zero then 0 else if k = "m" then -1 else if k = "n2" then 2 else 1

local macro "read_quotient_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  real_defined [$ts,*, weightedQuotientPrinted, weightedQuotientParent, rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansion,
    rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, sample, Function.update,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, Real.rpow_natCast, Real.rpow_intCast,
    intValue?_eq_some_iff, Expr.closed, assignmentWithIntegralValues, List.lookup])

local macro "read_quotient_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  norm_num [$ts,*, *, weightedQuotientPrinted, weightedQuotientParent, rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansion,
    rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, sample, Function.update,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    PowerExtension.complex, Complex.cpow_natCast, Complex.cpow_intCast, Complex.cpow_neg_one,
    Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
    PrincipalDomain.complex, evalWithPowers, intValue?_eq_some_iff, Expr.closed, assignmentWithIntegralValues, List.lookup])

private theorem lookup_printed (i : String × Expr) (hi : i ∈ weightedQuotientPrinted.integrals) :
    weightedQuotientPrinted.integrals.lookup i.1 = some i.2 := by
  simp [weightedQuotientPrinted, weightedQuotientParent, rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted,
    rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansion] at hi
  rcases hi with rfl | rfl <;> rfl

private theorem sample_real :
    (CoverageReading.real .none).SourceAt weightedQuotientPrinted (sample "d") 1 := by
  constructor
  · have hi : ∃ k : ℤ, (1 : ℝ) = k := ⟨1, by norm_num⟩
    read_quotient_real [CoverageReading.real, hi]
  · filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
    change 0 < x at hx
    have hq : 0 < 1+x^2 := by positivity
    read_quotient_real [CoverageReading.real, hx, hq]

private theorem sample_complex :
    (CoverageReading.complex .none).SourceAt weightedQuotientPrinted (sample "d") 1 := by
  constructor
  · have hi : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    read_quotient_complex [CoverageReading.complex, hi]
  · have hx : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    have hq : ∀ᶠ x : ℂ in 𝓝 1, 1+x^2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1+x^2) 1 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hx, hq] with x hx hq
    have hs := (Complex.mem_slitPlane_iff).1 hx
    have hxn := Complex.slitPlane_ne_zero hx
    have hqn := Complex.slitPlane_ne_zero hq
    have h1 : ∃ k : ℤ, (-1 : ℂ) = k := ⟨-1, by norm_num⟩
    have hp : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    read_quotient_complex [CoverageReading.complex, hx, hs, hxn, hq, hqn, h1, hp]

/-- With `d=0`, `m=-1`, `n2=2` and all other coefficients and orders one,
`x=1` is an interior source point but the displayed coefficient divides by `d e=0`. -/
theorem rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.heads .real := by
  intro h
  have hOn := h.2 (HeadInterpretation.none : HeadInterpretation ℝ) (by simp [HeadInterpretation.Admits,
    rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := weightedQuotientPrinted) rfl lookup_printed
    (sample "d") 1 sample_real.1 sample_real.2 ?_ hOn
  intro Φ
  read_quotient_real [CoverageReading.real, HeadInterpretation.none]

/-- The same assignment has a regular complex source neighborhood at `x=1`. -/
theorem rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.heads .complex := by
  intro h
  have hOn := (h.2 (HeadInterpretation.none : HeadInterpretation ℂ) (by simp [HeadInterpretation.Admits,
    rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.heads])).2.2
  refine not_holdsOnDomain_of_reduction_result_undefined (r := weightedQuotientPrinted) rfl lookup_printed
    (sample "d") 1 sample_complex.1 sample_complex.2 ?_ hOn
  intro Φ
  read_quotient_complex [CoverageReading.complex, HeadInterpretation.none]

abbrev weightedQuotientX := Expr.pow (.var "x") (.var "n2")
abbrev weightedQuotientSlot : ProductContext := .left
  (.right (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) .factor)
  (.pow (binomial "d" "e" (.pow (.var "x") (.var "n"))) (.int (-1)))

/-- Lower the numerator order without introducing `d e` or `f^n` in a divisor. -/
def rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionByBinomialOrderSplitting : CalculusRule :=
  { splitOrder weightedQuotientPrinted weightedQuotientSlot "a" "c" weightedQuotientX (.var "p") with
    id := weightedQuotientParent.id ++ "ByBinomialOrderSplitting"
    conditions := weightedQuotientPrinted.conditions
    legacyId := weightedQuotientPrinted.legacyId }

/-- No additional heads occur in the split expansion. -/
def rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionByBinomialOrderSplitting.heads : List HeadSemantics := []

abbrev weightedQuotientSplit := rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionByBinomialOrderSplitting

theorem rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionByBinomialOrderSplitting_holds_real :
    rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real (r := weightedQuotientPrinted) (C := weightedQuotientSlot) (X := weightedQuotientX) (Q := .var "p")
    (c := "a") (d := "c") ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionByBinomialOrderSplitting_holds_complex :
    rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex (r := weightedQuotientPrinted) (C := weightedQuotientSlot) (X := weightedQuotientX) (Q := .var "p")
    (c := "a") (d := "c") ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

theorem rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted_covered_by_variants_real :
    rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.CoveredByVariants rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.heads [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionByBinomialOrderSplitting] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, sample "d", 1, by simp [HeadInterpretation.Admits, rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.heads], sample_real⟩
  · intro E _ env x h
    exact ⟨rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionByBinomialOrderSplitting, by simp, h.1, h.2⟩

theorem rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted_covered_by_variants_complex :
    rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.CoveredByVariants rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.heads [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionByBinomialOrderSplitting] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, sample "d", 1, by simp [HeadInterpretation.Admits, rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.heads], sample_complex⟩
  · intro E _ env x h
    exact ⟨rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionByBinomialOrderSplitting, by simp, h.1, h.2⟩

end OSR.Rubi
