module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsHalfPowerExpansionsOffCut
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

/-- RUBI 1.2.3.3 #60: the real expansion on the positive half-line. -/
def rubi01_02_03_03Rule017BinomialOverBinomialExpansionPositiveArgument : CalculusRule := {
  rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut with
  id := "integration.rubi01_02_03_03Rule017BinomialOverBinomialExpansionPositiveArgument"
  offCutReal := [.var "x"]
  offCutComplex := []
  description := "RUBI 1.2.3.3 #60, for x > 0"
}

/-- The expansion uses only arithmetic and powers. -/
noncomputable def rubi01_02_03_03Rule017BinomialOverBinomialExpansionPositiveArgument.heads : List HeadSemantics := []

theorem rubi01_02_03_03Rule017BinomialOverBinomialExpansionPositiveArgument_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule017BinomialOverBinomialExpansionPositiveArgument.heads rubi01_02_03_03Rule017BinomialOverBinomialExpansionPositiveArgument .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_reduction_on_pos_x ⟨rfl, rfl, rfl, rfl⟩ (fun E => ?_) fun E => ?_
  · refine branchCutsLeaveAPoint_x_of_trinomial E _ _ fun env hc ⟨t, hF⟩ => ?_
    have hn := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule017BinomialOverBinomialExpansionPositiveArgument, rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut])
    read_rule at hn
    have ht := hF.self_of_nhds
    have hrule (x : ℝ) :
        DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
          (Function.update env "x" x) rubi01_02_03_03Rule017BinomialOverBinomialExpansionPositiveArgument.body ↔
          ((PowerExtension.realWithHeads E).powDefined x (env "n")) ∧
          ((PowerExtension.realWithHeads E).powDefined x (2 * env "n")) ∧
          env "a" + 0 * x ^ env "n" + env "c" * x ^ (2 * env "n") ≠ 0 := by
      simp only [rubi01_02_03_03Rule017BinomialOverBinomialExpansionPositiveArgument, rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut, rubi01_02_03_03Rule017BinomialOverBinomialExpansion]
      read_rule
      simp only [hn, realWithHeads_pow, zero_mul, add_zero, real_inverse_defined_iff]
    have ht' := (hrule t).1 ht
    refine ⟨env "a", 0, env "c", env "n", ⟨t, by tauto⟩, fun x hx hQ => (hrule x).2 ?_⟩
    exact ⟨.inl hx, .inl hx, hQ⟩
  · exact rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut_on_slit (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real

private theorem rubi01_02_03_03Rule017BinomialOverBinomialExpansionPositiveArgument_applies_real :
    let r := rubi01_02_03_03Rule017BinomialOverBinomialExpansionPositiveArgument
    let E : HeadInterpretation ℝ := HeadInterpretation.none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P oddHalfPowerRealSample c) ∧
      DefinedWithPowers I P oddHalfPowerRealSample (undefinedOnBranchCutsOf r.body r.offCutReal) ∧
      evalWithPowers I P oddHalfPowerRealSample r.body ≠ 0 := by
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩, ?_⟩
  all_goals
    simp only [rubi01_02_03_03Rule017BinomialOverBinomialExpansionPositiveArgument, rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut, rubi01_02_03_03Rule017BinomialOverBinomialExpansion,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [oddHalfPowerRealSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_natCast,
      intValue?_eq_some_iff]

/-- RUBI 1.2.3.3 #62: the real expansion on the positive half-line. -/
def rubi01_02_03_03Rule019BinomialOverBinomialExpansionPositiveArgument : CalculusRule := {
  rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut with
  id := "integration.rubi01_02_03_03Rule019BinomialOverBinomialExpansionPositiveArgument"
  offCutReal := [.var "x"]
  offCutComplex := []
  description := "RUBI 1.2.3.3 #62, for x > 0"
}

/-- The expansion uses only arithmetic and powers. -/
noncomputable def rubi01_02_03_03Rule019BinomialOverBinomialExpansionPositiveArgument.heads : List HeadSemantics := []

theorem rubi01_02_03_03Rule019BinomialOverBinomialExpansionPositiveArgument_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule019BinomialOverBinomialExpansionPositiveArgument.heads rubi01_02_03_03Rule019BinomialOverBinomialExpansionPositiveArgument .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_reduction_on_pos_x ⟨rfl, rfl, rfl, rfl⟩ (fun E => ?_) fun E => ?_
  · refine branchCutsLeaveAPoint_x_of_trinomial E _ _ fun env hc ⟨t, hF⟩ => ?_
    have hn := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule019BinomialOverBinomialExpansionPositiveArgument, rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut])
    read_rule at hn
    have ht := hF.self_of_nhds
    have hrule (x : ℝ) :
        DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
          (Function.update env "x" x) rubi01_02_03_03Rule019BinomialOverBinomialExpansionPositiveArgument.body ↔
          ((PowerExtension.realWithHeads E).powDefined x (env "n")) ∧
          ((PowerExtension.realWithHeads E).powDefined x (2 * env "n")) ∧
          env "a" + 0 * x ^ env "n" + env "c" * x ^ (2 * env "n") ≠ 0 := by
      simp only [rubi01_02_03_03Rule019BinomialOverBinomialExpansionPositiveArgument, rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut, rubi01_02_03_03Rule019BinomialOverBinomialExpansion]
      read_rule
      simp only [hn, realWithHeads_pow, zero_mul, add_zero, real_inverse_defined_iff]
    have ht' := (hrule t).1 ht
    refine ⟨env "a", 0, env "c", env "n", ⟨t, by tauto⟩, fun x hx hQ => (hrule x).2 ?_⟩
    exact ⟨.inl hx, .inl hx, hQ⟩
  · exact rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut_on_slit (InterpretationLawsNearPoint.realWithHeads E) root_defined_of_pow_defined_of_not_int_real

private theorem rubi01_02_03_03Rule019BinomialOverBinomialExpansionPositiveArgument_applies_real :
    let r := rubi01_02_03_03Rule019BinomialOverBinomialExpansionPositiveArgument
    let E : HeadInterpretation ℝ := HeadInterpretation.none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P oddHalfPowerRealSample c) ∧
      DefinedWithPowers I P oddHalfPowerRealSample (undefinedOnBranchCutsOf r.body r.offCutReal) ∧
      evalWithPowers I P oddHalfPowerRealSample r.body ≠ 0 := by
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩, ?_⟩
  all_goals
    simp only [rubi01_02_03_03Rule019BinomialOverBinomialExpansionPositiveArgument, rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut, rubi01_02_03_03Rule019BinomialOverBinomialExpansion,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [oddHalfPowerRealSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_natCast,
      intValue?_eq_some_iff]

/-- RUBI 1.2.3.3 #69: the real expansion on the positive half-line. -/
def rubi01_02_03_03Rule027BinomialOverTrinomialExpansionPositiveArgument : CalculusRule := {
  rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut with
  id := "integration.rubi01_02_03_03Rule027BinomialOverTrinomialExpansionPositiveArgument"
  offCutReal := [.var "x"]
  offCutComplex := []
  description := "RUBI 1.2.3.3 #69, for x > 0"
}

/-- The expansion uses only arithmetic and powers. -/
noncomputable def rubi01_02_03_03Rule027BinomialOverTrinomialExpansionPositiveArgument.heads : List HeadSemantics := []

theorem rubi01_02_03_03Rule027BinomialOverTrinomialExpansionPositiveArgument_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule027BinomialOverTrinomialExpansionPositiveArgument.heads rubi01_02_03_03Rule027BinomialOverTrinomialExpansionPositiveArgument .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_reduction_on_pos_x ⟨rfl, rfl, rfl, rfl⟩ (fun E => ?_) fun E => ?_
  · refine branchCutsLeaveAPoint_x_of_trinomial E _ _ fun env hc ⟨t, hF⟩ => ?_
    have hn := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule027BinomialOverTrinomialExpansionPositiveArgument, rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut])
    read_rule at hn
    have ht := hF.self_of_nhds
    have hrule (x : ℝ) :
        DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
          (Function.update env "x" x) rubi01_02_03_03Rule027BinomialOverTrinomialExpansionPositiveArgument.body ↔
          ((PowerExtension.realWithHeads E).powDefined x (env "n")) ∧
          ((PowerExtension.realWithHeads E).powDefined x (2 * env "n")) ∧
          env "a" + env "b" * x ^ env "n" + env "c" * x ^ (2 * env "n") ≠ 0 := by
      simp only [rubi01_02_03_03Rule027BinomialOverTrinomialExpansionPositiveArgument, rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_03Rule027BinomialOverTrinomialExpansion]
      read_rule
      simp only [hn, realWithHeads_pow, zero_mul, add_zero, real_inverse_defined_iff]
      tauto
    have ht' := (hrule t).1 ht
    refine ⟨env "a", env "b", env "c", env "n", ⟨t, by tauto⟩, fun x hx hQ => (hrule x).2 ?_⟩
    exact ⟨.inl hx, .inl hx, hQ⟩
  · exact rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut_on_slit (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real

private theorem rubi01_02_03_03Rule027BinomialOverTrinomialExpansionPositiveArgument_applies_real :
    let r := rubi01_02_03_03Rule027BinomialOverTrinomialExpansionPositiveArgument
    let E : HeadInterpretation ℝ := HeadInterpretation.none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P oddHalfPowerRealSample c) ∧
      DefinedWithPowers I P oddHalfPowerRealSample (undefinedOnBranchCutsOf r.body r.offCutReal) ∧
      evalWithPowers I P oddHalfPowerRealSample r.body ≠ 0 := by
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩, ?_⟩
  all_goals
    simp only [rubi01_02_03_03Rule027BinomialOverTrinomialExpansionPositiveArgument, rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_03Rule027BinomialOverTrinomialExpansion,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [oddHalfPowerRealSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_natCast,
      intValue?_eq_some_iff]

end OSR.Rubi
