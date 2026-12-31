module

public import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsOfWrittenRadicalReductionsAtAffineCollisions
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section
noncomputable section

/-!
# Radical-weighted affine powers without determinant division

Split the powered affine factor without combining any radical weights. This
works when the written determinant vanishes and when a coefficient of the
powered affine factor is zero. The source integrand is unchanged.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample
open OSR.Toolkit OSR.Toolkit.BinomialOrderSplitting Filter Topology

namespace RadicalWeightedFourAffinePowerSplits

abbrev x := Expr.var "x"
abbrev v := Expr.var
abbrev mul := Expr.app2 .mul
abbrev inv (e : Expr) := Expr.pow e (.int (-1))
abbrev rad (c d : String) := Expr.app2 .root (binomial c d x) (.int 2)

private def sample (s : String) : ℝ := if s = "m" then -2 else 1
private theorem source_positive : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

end RadicalWeightedFourAffinePowerSplits

open RadicalWeightedFourAffinePowerSplits

/-- The printed recurrence with exactly the release selectors. -/
def rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectors : CalculusRule :=
  { rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted with
    id := rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction.id ++ "OnWrittenSelectors"
    conditions := rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted.conditions.take 2 }

abbrev twoNumeratorRoots : ProductContext := .left (.left (.left .factor (rad "e" "f")) (rad "g" "h")) (inv (rad "c" "d"))

/-- All affine coefficients are one and `m=-2`. The source is regular near
`x=0`, but the printed result divides by a zero affine determinant. -/
theorem rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectors.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectors, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectors, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [source_positive] with v hv
    real_defined [r, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectors, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectors, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- Keep the literal radical weights in both residuals; split only the powered affine factor. -/
def rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectors twoNumeratorRoots "a" "b" x (v "m")

def rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectorsByBinomialOrderSplitting.heads
      rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectorsByBinomialOrderSplitting .real :=
  splitOrder_holds_real (r := rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectors) (C := twoNumeratorRoots)
    (c := "a") (d := "b") (X := x) (Q := v "m") (by decide) (by decide) (by decide) (by decide) rfl (by decide)

def rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectors.heads : List HeadSemantics := []

theorem rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectors rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectors.heads [rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  let E : HeadInterpretation ℝ := .none
  refine ⟨by simp, ?_, ⟨E, sample, 0, by simp [HeadInterpretation.Admits, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectors.heads], ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectors, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, sample,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff]
  · simp only [CoverageReading.real]
    filter_upwards [source_positive] with x hx
    real_defined [rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionOnWrittenSelectors, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionAsPrinted, rubi01_01_01_04Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, sample,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      intValue?_eq_some_iff, Function.update, hx, hx.ne', Real.sqrt_pos.2 hx, (Real.rpow_pos_of_pos hx (1/3)).ne']
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- The printed recurrence with exactly the release selectors. -/
def rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectors : CalculusRule :=
  { rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted with
    id := rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction.id ++ "OnWrittenSelectors"
    conditions := rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted.conditions.take 2 }

abbrev threeDenominatorRoots : ProductContext := .left .factor (inv (mul (mul (rad "c" "d") (rad "e" "f")) (rad "g" "h")))

/-- All affine coefficients are one and `m=-2`. The source is regular near
`x=0`, but the printed result divides by a zero affine determinant. -/
theorem rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectors.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectors, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectors, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [source_positive] with v hv
    real_defined [r, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectors, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectors, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- Keep the literal radical weights in both residuals; split only the powered affine factor. -/
def rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectors threeDenominatorRoots "a" "b" x (v "m")

def rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectorsByBinomialOrderSplitting.heads
      rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectorsByBinomialOrderSplitting .real :=
  splitOrder_holds_real (r := rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectors) (C := threeDenominatorRoots)
    (c := "a") (d := "b") (X := x) (Q := v "m") (by decide) (by decide) (by decide) (by decide) rfl (by decide)

def rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectors.heads : List HeadSemantics := []

theorem rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectors rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectors.heads [rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  let E : HeadInterpretation ℝ := .none
  refine ⟨by simp, ?_, ⟨E, sample, 0, by simp [HeadInterpretation.Admits, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectors.heads], ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectors, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction, sample,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff]
  · simp only [CoverageReading.real]
    filter_upwards [source_positive] with x hx
    real_defined [rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionOnWrittenSelectors, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction, sample,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      intValue?_eq_some_iff, Function.update, hx, hx.ne', Real.sqrt_pos.2 hx, (Real.rpow_pos_of_pos hx (1/3)).ne']
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- The printed recurrence with exactly the release selectors. -/
def rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectors : CalculusRule :=
  { rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted with
    id := rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction.id ++ "OnWrittenSelectors"
    conditions := rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted.conditions.take 2 }

abbrev oneNumeratorRoot : ProductContext := .left (.left .factor (rad "c" "d")) (inv (mul (rad "e" "f") (rad "g" "h")))

/-- All affine coefficients are one and `m=-2`. The source is regular near
`x=0`, but the printed result divides by a zero affine determinant. -/
theorem rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectors.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectors, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectors, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [source_positive] with v hv
    real_defined [r, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectors, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv]
  · intro Φ
    real_defined [r, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectors, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- Keep the literal radical weights in both residuals; split only the powered affine factor. -/
def rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectors oneNumeratorRoot "a" "b" x (v "m")

def rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectorsByBinomialOrderSplitting.heads
      rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectorsByBinomialOrderSplitting .real :=
  splitOrder_holds_real (r := rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectors) (C := oneNumeratorRoot)
    (c := "a") (d := "b") (X := x) (Q := v "m") (by decide) (by decide) (by decide) (by decide) rfl (by decide)

def rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectors.heads : List HeadSemantics := []

theorem rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectors rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectors.heads [rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  let E : HeadInterpretation ℝ := .none
  refine ⟨by simp, ?_, ⟨E, sample, 0, by simp [HeadInterpretation.Admits, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectors.heads], ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectors, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, sample,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff]
  · simp only [CoverageReading.real]
    filter_upwards [source_positive] with x hx
    real_defined [rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionOnWrittenSelectors, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionAsPrinted, rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, sample,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      intValue?_eq_some_iff, Function.update, hx, hx.ne', Real.sqrt_pos.2 hx, (Real.rpow_pos_of_pos hx (1/3)).ne']
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

end OSR.Rubi
