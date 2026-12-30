module

public import OSR.Rubi.Chapter03.Section03_01_01.ProofsRules001To002Part2
public import OSR.Toolkit.VariantCoverage

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "source" => rubi03_01_01Rule001LogOfXPowerClosedForm
local notation "stationary" => rubi03_01_01Rule001LogOfXPowerClosedFormAtZeroOrder
local notation "offCut" => rubi03_01_01Rule001LogOfXPowerClosedFormAwayFromBranchCuts

/-- At `c = n = 1` and `x = -1`, the written logarithm has a value on a neighborhood.
Neither the zero-order case nor the case off the logarithm's cut applies there. -/
theorem rubi03_01_01Rule001LogOfXPowerClosedForm_not_covered_by_existing_variants_complex :
    ¬ CalculusRule.CoveredByVariants source [] [stationary, offCut] .complex := by
  let E : HeadInterpretation ℂ := .none
  let env : String → ℂ := fun _ => 1
  intro h
  have hsrc : (CoverageReading.complex E).SourceAt source env (-1) := by
    refine ⟨by simp [rubi03_01_01Rule001LogOfXPowerClosedForm], ?_⟩
    have hv : ∀ᶠ v : ℂ in 𝓝 (-1), v ≠ 0 :=
      isOpen_ne.mem_nhds (by norm_num : (-1 : ℂ) ≠ 0)
    filter_upwards [hv] with v hv
    norm_num [CoverageReading.complex, rubi03_01_01Rule001LogOfXPowerClosedForm,
      logarithmOfCoefficientTimesXPower, Toolkit.productExpression, Toolkit.variableX, variableExpression,
      Toolkit.logarithmExpression, env, Function.update, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, Complex.cpow_one, hv]
    exact Or.inr ⟨1, by norm_num⟩
  obtain ⟨v, hv, happ⟩ := h.2.2.2 E (by simp [HeadInterpretation.Admits]) env (-1) hsrc
  rcases List.mem_cons.mp hv with rfl | hv
  · have hn := happ.1 _ List.mem_cons_self
    norm_num [CoverageReading.complex, rubi03_01_01Rule001LogOfXPowerClosedFormAtZeroOrder,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, env] at hn
  · obtain rfl := List.mem_singleton.mp hv
    have ht := happ.2.self_of_nhds
    norm_num [CoverageReading.complex, rubi03_01_01Rule001LogOfXPowerClosedFormAwayFromBranchCuts,
      rubi03_01_01Rule001LogOfXPowerClosedForm, logarithmOfCoefficientTimesXPower, Toolkit.productExpression,
      Toolkit.variableX, variableExpression, Toolkit.logarithmExpression, env, Function.update,
      HasValueOffCuts, evalWithPowers, undefinedOnBranchCutsOf, undefinedAtZerosOf,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, Complex.cpow_one, Complex.mem_slitPlane_iff,
      intValue?_eq_some_iff] at ht
    obtain ⟨k, hk⟩ := ht.2
    have hr := congrArg Complex.re hk
    norm_num at hr
    have hk' : (2 * k : ℤ) = 1 := by exact_mod_cast (show 2 * (k : ℝ) = 1 by linarith)
    omega

end OSR.Rubi
