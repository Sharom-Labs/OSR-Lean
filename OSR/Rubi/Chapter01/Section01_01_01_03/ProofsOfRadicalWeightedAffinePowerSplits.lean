module

public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsOfWrittenReductionsAtAffineCollisions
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

namespace RadicalWeightedThreeAffinePowerSplits

abbrev x := Expr.var "x"
abbrev v := Expr.var
abbrev mul := Expr.app2 .mul
abbrev inv (e : Expr) := Expr.pow e (.int (-1))
abbrev third (c d : String) := Expr.pow (binomial c d x) (mul (.int 1) (inv (.int 3)))

private def sample (s : String) : ℝ := if s = "m" then -2 else 1
private theorem source_positive : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

end RadicalWeightedThreeAffinePowerSplits

open RadicalWeightedThreeAffinePowerSplits

/-- The printed recurrence with exactly the release selectors. -/
def rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectors : CalculusRule :=
  { rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted with
    id := rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction.id ++ "OnWrittenSelectors"
    conditions := rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted.conditions.take 3 }

abbrev cubeRootWeight : ProductContext := .left .factor (inv (mul (third "c" "d") (third "e" "f")))

/-- All affine coefficients are one and `m=-2`. The source is regular near
`x=0`, but the printed result divides by a zero affine determinant. -/
theorem rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectors.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectors, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectors, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [source_positive] with v hv
    real_defined [r, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectors, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv, (Real.rpow_pos_of_pos hv (1 / 3)).ne']
  · intro Φ
    real_defined [r, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectors, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- Keep the literal radical weights in both residuals; split only the powered affine factor. -/
def rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectors cubeRootWeight "a" "b" x (v "m")

def rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectorsByBinomialOrderSplitting.heads
      rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectorsByBinomialOrderSplitting .real :=
  splitOrder_holds_real (r := rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectors) (C := cubeRootWeight)
    (c := "a") (d := "b") (X := x) (Q := v "m") (by decide) (by decide) (by decide) (by decide) rfl (by decide)

def rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectors.heads : List HeadSemantics := []

theorem rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectors rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectors.heads [rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  let E : HeadInterpretation ℝ := .none
  refine ⟨by simp, ?_, ⟨E, sample, 0, by simp [HeadInterpretation.Admits, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectors.heads], ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectors, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction, sample,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff]
  · simp only [CoverageReading.real]
    filter_upwards [source_positive] with x hx
    real_defined [rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionOnWrittenSelectors, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionAsPrinted, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction, sample,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      intValue?_eq_some_iff, Function.update, hx, hx.ne', Real.sqrt_pos.2 hx, (Real.rpow_pos_of_pos hx (1/3)).ne']
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

end OSR.Rubi
