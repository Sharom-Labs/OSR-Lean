module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Real.Basic
public import OSR.Toolkit.RubiProvenance
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsLinearPowersBesideQuadraticRootsByExpansion
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsLinearPowersBesideQuadraticRootsByReduction
import OSR.FractionalPower.PrincipalValues.ConditionsOffCuts
import OSR.FractionalPower.PrincipalValues.RadicandsFromConditions
import OSR.FractionalPower.PrincipalValues.TurnedBranchLaws

@[expose] public section

/-!
# Linear powers beside quadratic roots, with principal values

The conditions keep `c + d x` off the cut: either `n` is no integer and `(c + d x) ^ n` has a value, or `d = 0` and `c`
is off the cut.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem linear_radicand_off_cut {E : HeadInterpretation ℂ}
    (hE : E.Admits HeadSemantics.complex [OSR.Heads.offCutComplex]) {env : String → ℂ} {v : ℂ}
    (h1 : ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      .complex env (.or (.nint (.var "n")) (.eq (.var "d") (.int 0))))
    (h2 : ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      .complex env (.or (.ne (.var "d") (.int 0)) (.offCutComplex (.var "c"))))
    (h : (PowerExtension.complexWithHeads E).powDefined (env "c" + env "d" * v) (env "n")) :
    env "c" + env "d" * v ∈ Complex.slitPlane := by
  rcases h1 with h1 | h1
  · exact h.resolve_right fun ⟨_, k, hk⟩ => h1.2 ⟨k, (intValue?_eq_some_iff _ _).2 hk⟩
  · have d0 : env "d" = 0 := by simpa [evalWithPowers] using h1.2.2
    rcases h2 with h2 | h2
    · exact absurd (by simp [evalWithPowers, d0]) h2.2.2
    · have hc := (off_cut_of_offCutComplex (hE OSR.Heads.offCutComplex (by simp) _ rfl)
        (conditionHoldsWithPowers_of_conditionHoldsWithPrincipalValues (PrincipalValueLaws.complexWithHeads E) (by decide) h2)).2
      simpa [d0, evalWithPowers] using hc

theorem rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers_holds_with_principal_values :
    rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.HoldsWithPrincipalValuesWithHeads rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned_of_radicands [.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))] (by decide) rfl rfl rfl
    rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers_holds_complex.1
    (fun E hE env hc v hv e he => by
      obtain rfl := List.mem_singleton.1 he
      have h1 := hc _ (List.mem_cons_self ..)
      have h2 := hc _ (List.mem_of_getLast? (l := rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.conditions) rfl)
      simp only [rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers, rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut, rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion,
        HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables] at hv ⊢
      simp [CalculusRule.residualIntegralHoles] at hv ⊢
      exact linear_radicand_off_cut hE h1 h2 hv.1.1)
    fun E _ δ h0 h1 => (rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLawsNearPoint.turned E h0 h1)
      (root_defined_of_pow_defined_of_not_int_turned E δ)).of_implied_conditions (.of_subset fun _ => List.mem_append_left _)

theorem rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers_holds_with_principal_values :
    rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.HoldsWithPrincipalValuesWithHeads rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned_of_radicands [.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))] (by decide) rfl rfl rfl
    rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers_holds_complex.1
    (fun E hE env hc v hv e he => by
      obtain rfl := List.mem_singleton.1 he
      have h1 := hc _ (List.mem_cons_self ..)
      have h2 := hc _ (List.mem_of_getLast? (l := rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.conditions) rfl)
      simp only [rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers, rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut, rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion,
        HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables] at hv ⊢
      simp [CalculusRule.residualIntegralHoles] at hv ⊢
      exact linear_radicand_off_cut hE h1 h2 hv.1.1)
    fun E _ δ h0 h1 => (rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLawsNearPoint.turned E h0 h1)
      (root_defined_of_pow_defined_of_not_int_turned E δ)).of_implied_conditions (.of_subset fun _ => List.mem_append_left _)

theorem rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers_holds_with_principal_values :
    rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.HoldsWithPrincipalValuesWithHeads rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned_of_radicands [.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))] (by decide) rfl rfl rfl
    rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers_holds_complex.1
    (fun E hE env hc v hv e he => by
      obtain rfl := List.mem_singleton.1 he
      have h1 := hc _ (List.mem_cons_self ..)
      have h2 := hc _ (List.mem_of_getLast? (l := rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.conditions) rfl)
      simp only [rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers, rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut, rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion,
        HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables] at hv ⊢
      simp [CalculusRule.residualIntegralHoles] at hv ⊢
      exact linear_radicand_off_cut hE h1 h2 hv.1)
    fun E _ δ h0 h1 => (rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1)
      (root_defined_of_pow_defined_of_not_int_turned E δ)).of_implied_conditions (.of_subset fun _ => List.mem_append_left _)

theorem rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers_holds_with_principal_values :
    rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.HoldsWithPrincipalValuesWithHeads rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned_of_radicands [.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))] (by decide) rfl rfl rfl
    rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers_holds_complex.1
    (fun E hE env hc v hv e he => by
      obtain rfl := List.mem_singleton.1 he
      have h1 := hc _ (List.mem_cons_self ..)
      have h2 := hc _ (List.mem_of_getLast? (l := rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.conditions) rfl)
      simp only [rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers, rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut, rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion,
        HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables] at hv ⊢
      simp [CalculusRule.residualIntegralHoles] at hv ⊢
      exact linear_radicand_off_cut hE h1 h2 hv.1)
    fun E _ δ h0 h1 => (rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1)
      (root_defined_of_pow_defined_of_not_int_turned E δ)).of_implied_conditions (.of_subset fun _ => List.mem_append_left _)

theorem rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers_holds_with_principal_values :
    rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.HoldsWithPrincipalValuesWithHeads rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned_of_radicands [.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))] (by decide) rfl rfl rfl
    rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers_holds_complex.1
    (fun E hE env hc v hv e he => by
      obtain rfl := List.mem_singleton.1 he
      have h1 := hc _ (List.mem_cons_self ..)
      have h2 := hc _ (List.mem_of_getLast? (l := rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.conditions) rfl)
      simp only [rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers, rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut, rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction,
        HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables] at hv ⊢
      simp [CalculusRule.residualIntegralHoles] at hv ⊢
      exact linear_radicand_off_cut hE h1 h2 hv.1.2)
    fun E _ δ h0 h1 => (rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1) (QuadraticRadicandNonzeroLaw.turned E h0 h1)
      (root_defined_of_pow_defined_of_not_int_turned E δ)).of_implied_conditions (.of_subset fun _ => List.mem_append_left _)

theorem rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers_holds_with_principal_values :
    rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.HoldsWithPrincipalValuesWithHeads rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned_of_radicands [.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))] (by decide) rfl rfl rfl
    rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers_holds_complex.1
    (fun E hE env hc v hv e he => by
      obtain rfl := List.mem_singleton.1 he
      have h1 := hc _ (List.mem_cons_self ..)
      have h2 := hc _ (List.mem_of_getLast? (l := rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.conditions) rfl)
      simp only [rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers, rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut, rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction,
        HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables] at hv ⊢
      simp [CalculusRule.residualIntegralHoles] at hv ⊢
      exact linear_radicand_off_cut hE h1 h2 hv.1.2)
    fun E _ δ h0 h1 => (rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1)
      (root_defined_of_pow_defined_of_not_int_turned E δ)).of_implied_conditions (.of_subset fun _ => List.mem_append_left _)

end OSR.Rubi
