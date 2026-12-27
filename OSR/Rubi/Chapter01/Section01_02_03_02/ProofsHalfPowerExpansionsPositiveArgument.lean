module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsHalfPowerExpansionsOffCut
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.HalfPowerPositiveRange
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Half-power expansions on the positive real axis -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At `x = 1`: `n = 1`, `n2 = 2`, and the remaining parameters are 1. -/
private def oddHalfPowerRealSample : String → ℝ := fun s => if s = "n2" then 2 else 1

/-- RUBI 1.2.3.2 #33: the real expansion on the positive half-line. -/
def rubi01_02_03_02Rule023XPowerOverTrinomialExpansionPositiveArgument : CalculusRule := {
  rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut with
  id := "integration.rubi01_02_03_02Rule023XPowerOverTrinomialExpansionPositiveArgument"
  offCutReal := [.var "x"]
  offCutComplex := []
  description := "RUBI 1.2.3.2 #33, for x > 0"
}

/-- The expansion uses only arithmetic and powers. -/
noncomputable def rubi01_02_03_02Rule023XPowerOverTrinomialExpansionPositiveArgument.heads : List HeadSemantics := []

theorem rubi01_02_03_02Rule023XPowerOverTrinomialExpansionPositiveArgument_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule023XPowerOverTrinomialExpansionPositiveArgument.heads rubi01_02_03_02Rule023XPowerOverTrinomialExpansionPositiveArgument .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_reduction_on_pos_x ⟨rfl, rfl, rfl, rfl⟩ (fun E => ?_) fun E => ?_
  · refine branchCutsLeaveAPoint_x_of_trinomial E _ _ fun env hc ⟨t, hF⟩ => ?_
    have hn := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_02Rule023XPowerOverTrinomialExpansionPositiveArgument, rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut])
    read_rule at hn
    have ht := hF.self_of_nhds
    have hrule (x : ℝ) :
        DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
          (Function.update env "x" x) rubi01_02_03_02Rule023XPowerOverTrinomialExpansionPositiveArgument.body ↔
          ((PowerExtension.realWithHeads E).powDefined x (env "m")) ∧
          ((PowerExtension.realWithHeads E).powDefined x (env "n")) ∧
          ((PowerExtension.realWithHeads E).powDefined x (2 * env "n")) ∧
          env "a" + env "b" * x ^ env "n" + env "c" * x ^ (2 * env "n") ≠ 0 := by
      simp only [rubi01_02_03_02Rule023XPowerOverTrinomialExpansionPositiveArgument, rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_02Rule023XPowerOverTrinomialExpansion]
      read_rule
      simp only [hn, realWithHeads_pow, zero_mul, add_zero, real_inverse_defined_iff]
      tauto
    have ht' := (hrule t).1 ht
    refine ⟨env "a", env "b", env "c", env "n", ⟨t, by tauto⟩, fun x hx hQ => (hrule x).2 ?_⟩
    exact ⟨.inl hx, .inl hx, .inl hx, hQ⟩
  · exact rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut_on_slit (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real

private theorem rubi01_02_03_02Rule023XPowerOverTrinomialExpansionPositiveArgument_applies_real :
    let r := rubi01_02_03_02Rule023XPowerOverTrinomialExpansionPositiveArgument
    let E : HeadInterpretation ℝ := HeadInterpretation.none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P oddHalfPowerRealSample c) ∧
      DefinedWithPowers I P oddHalfPowerRealSample (undefinedOnBranchCutsOf r.body r.offCutReal) ∧
      evalWithPowers I P oddHalfPowerRealSample r.body ≠ 0 := by
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩, ?_⟩
  all_goals
    simp only [rubi01_02_03_02Rule023XPowerOverTrinomialExpansionPositiveArgument, rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_02Rule023XPowerOverTrinomialExpansion,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [oddHalfPowerRealSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_natCast,
      intValue?_eq_some_iff]

/-- RUBI 1.2.3.2 #34: the real expansion on the positive half-line. -/
def rubi01_02_03_02Rule024XPowerOverTrinomialExpansionPositiveArgument : CalculusRule := {
  rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut with
  id := "integration.rubi01_02_03_02Rule024XPowerOverTrinomialExpansionPositiveArgument"
  offCutReal := [.var "x"]
  offCutComplex := []
  description := "RUBI 1.2.3.2 #34, for x > 0"
}

/-- The expansion uses only arithmetic and powers. -/
noncomputable def rubi01_02_03_02Rule024XPowerOverTrinomialExpansionPositiveArgument.heads : List HeadSemantics := []

theorem rubi01_02_03_02Rule024XPowerOverTrinomialExpansionPositiveArgument_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule024XPowerOverTrinomialExpansionPositiveArgument.heads rubi01_02_03_02Rule024XPowerOverTrinomialExpansionPositiveArgument .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_reduction_on_pos_x ⟨rfl, rfl, rfl, rfl⟩ (fun E => ?_) fun E => ?_
  · refine branchCutsLeaveAPoint_x_of_trinomial E _ _ fun env hc ⟨t, hF⟩ => ?_
    have hn := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_02Rule024XPowerOverTrinomialExpansionPositiveArgument, rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut])
    read_rule at hn
    have ht := hF.self_of_nhds
    have hrule (x : ℝ) :
        DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
          (Function.update env "x" x) rubi01_02_03_02Rule024XPowerOverTrinomialExpansionPositiveArgument.body ↔
          ((PowerExtension.realWithHeads E).powDefined x (env "m")) ∧
          ((PowerExtension.realWithHeads E).powDefined x (env "n")) ∧
          ((PowerExtension.realWithHeads E).powDefined x (2 * env "n")) ∧
          env "a" + env "b" * x ^ env "n" + env "c" * x ^ (2 * env "n") ≠ 0 := by
      simp only [rubi01_02_03_02Rule024XPowerOverTrinomialExpansionPositiveArgument, rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_02Rule024XPowerOverTrinomialExpansion]
      read_rule
      simp only [hn, realWithHeads_pow, zero_mul, add_zero, real_inverse_defined_iff]
      tauto
    have ht' := (hrule t).1 ht
    refine ⟨env "a", env "b", env "c", env "n", ⟨t, by tauto⟩, fun x hx hQ => (hrule x).2 ?_⟩
    exact ⟨.inl hx, .inl hx, .inl hx, hQ⟩
  · exact rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut_on_slit (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real

private theorem rubi01_02_03_02Rule024XPowerOverTrinomialExpansionPositiveArgument_applies_real :
    let r := rubi01_02_03_02Rule024XPowerOverTrinomialExpansionPositiveArgument
    let E : HeadInterpretation ℝ := HeadInterpretation.none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P oddHalfPowerRealSample c) ∧
      DefinedWithPowers I P oddHalfPowerRealSample (undefinedOnBranchCutsOf r.body r.offCutReal) ∧
      evalWithPowers I P oddHalfPowerRealSample r.body ≠ 0 := by
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩, ?_⟩
  all_goals
    simp only [rubi01_02_03_02Rule024XPowerOverTrinomialExpansionPositiveArgument, rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_02Rule024XPowerOverTrinomialExpansion,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [oddHalfPowerRealSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_natCast,
      intValue?_eq_some_iff]

end OSR.Rubi
