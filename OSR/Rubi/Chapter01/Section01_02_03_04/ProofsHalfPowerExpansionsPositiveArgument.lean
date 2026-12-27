module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsHalfPowerExpansionsOffCut
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.HalfPowerPositiveRange
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Half-power expansions on the positive real axis -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At `x = 1`: `n = 1`, `n2 = 2`, and `f = -1`, with all other parameters 1. -/
private def oddHalfPowerRealSample : String → ℝ := fun s => if s = "n2" then 2 else if s = "f" then -1 else 1

/-- RUBI 1.2.3.4 #109: the real expansion on the positive half-line. -/
def rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionPositiveArgument : CalculusRule := {
  rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut with
  id := "integration.rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionPositiveArgument"
  conditions := rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.conditions ++ [.or (.int (.var "m")) (.gt (.var "f") (.int 0))]
  offCutReal := [.var "x"]
  offCutComplex := []
  description := "RUBI 1.2.3.4 #109, for x > 0"
}

/-- The expansion uses only arithmetic and powers. -/
noncomputable def rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionPositiveArgument.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionPositiveArgument_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionPositiveArgument.heads rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionPositiveArgument .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_reduction_on_pos_x ⟨rfl, rfl, rfl, rfl⟩ (fun E => ?_) fun E => ?_
  · refine branchCutsLeaveAPoint_x_of_trinomial E _ _ fun env hc ⟨t, hF⟩ => ?_
    have hn := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionPositiveArgument, rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut])
    read_rule at hn
    have ht := hF.self_of_nhds
    have hrule (x : ℝ) :
        DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
          (Function.update env "x" x) rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionPositiveArgument.body ↔
          ((PowerExtension.realWithHeads E).powDefined (env "f" * x) (env "m")) ∧
          ((PowerExtension.realWithHeads E).powDefined x (env "n")) ∧
          ((PowerExtension.realWithHeads E).powDefined x (2 * env "n")) ∧
          env "a" + env "b" * x ^ env "n" + env "c" * x ^ (2 * env "n") ≠ 0 := by
      simp only [rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionPositiveArgument, rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion]
      read_rule
      simp only [hn, realWithHeads_pow, zero_mul, add_zero, real_inverse_defined_iff]
      tauto
    have ht' := (hrule t).1 ht
    refine ⟨env "a", env "b", env "c", env "n", ⟨t, by tauto⟩, fun x hx hQ => (hrule x).2 ?_⟩
    have hf0 := left_ne_zero_of_mul ((InterpretationLaws.realWithHeads E).pow.ne_zero _ _ ht'.1)
    have hm : (∃ k : ℤ, env "m" = k) ∨ 0 < env "f" := by
      have hm := hc (.or (.int (.var "m")) (.gt (.var "f") (.int 0))) (by simp [rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionPositiveArgument])
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.real, intValue?_eq_some_iff] using hm
    refine ⟨?_, .inl hx, .inl hx, hQ⟩
    rcases hm with ⟨k, hk⟩ | hf
    · rw [hk]
      exact (InterpretationLaws.realWithHeads E).pow.int_defined _ _ (mul_ne_zero hf0 hx.ne')
    · exact .inl (mul_pos hf hx)
  · intro env hc
    apply rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut_on_slit (InterpretationLawsNearPoint.realWithHeads E) root_defined_of_pow_defined_of_not_int_real env
    exact fun c h => hc c (List.mem_append_left _ h)

private theorem rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionPositiveArgument_applies_real :
    let r := rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionPositiveArgument
    let E : HeadInterpretation ℝ := HeadInterpretation.none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P oddHalfPowerRealSample c) ∧
      DefinedWithPowers I P oddHalfPowerRealSample (undefinedOnBranchCutsOf r.body r.offCutReal) ∧
      evalWithPowers I P oddHalfPowerRealSample r.body ≠ 0 := by
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩, ?_⟩
  all_goals
    simp only [rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionPositiveArgument, rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [oddHalfPowerRealSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_natCast,
      intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

/-- RUBI 1.2.3.4 #111: the real expansion on the positive half-line. -/
def rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionPositiveArgument : CalculusRule := {
  rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut with
  id := "integration.rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionPositiveArgument"
  conditions := rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.conditions ++ [.or (.int (.var "m")) (.gt (.var "f") (.int 0))]
  offCutReal := [.var "x"]
  offCutComplex := []
  description := "RUBI 1.2.3.4 #111, for x > 0"
}

/-- The expansion uses only arithmetic and powers. -/
noncomputable def rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionPositiveArgument.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionPositiveArgument_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionPositiveArgument.heads rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionPositiveArgument .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_reduction_on_pos_x ⟨rfl, rfl, rfl, rfl⟩ (fun E => ?_) fun E => ?_
  · refine branchCutsLeaveAPoint_x_of_trinomial E _ _ fun env hc ⟨t, hF⟩ => ?_
    have hn := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionPositiveArgument, rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut])
    read_rule at hn
    have ht := hF.self_of_nhds
    have hrule (x : ℝ) :
        DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
          (Function.update env "x" x) rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionPositiveArgument.body ↔
          ((PowerExtension.realWithHeads E).powDefined (env "f" * x) (env "m")) ∧
          ((PowerExtension.realWithHeads E).powDefined x (env "n")) ∧
          ((PowerExtension.realWithHeads E).powDefined x (2 * env "n")) ∧
          env "a" + env "b" * x ^ env "n" + env "c" * x ^ (2 * env "n") ≠ 0 := by
      simp only [rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionPositiveArgument, rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion]
      read_rule
      simp only [hn, realWithHeads_pow, zero_mul, add_zero, real_inverse_defined_iff]
      tauto
    have ht' := (hrule t).1 ht
    refine ⟨env "a", env "b", env "c", env "n", ⟨t, by tauto⟩, fun x hx hQ => (hrule x).2 ?_⟩
    have hf0 := left_ne_zero_of_mul ((InterpretationLaws.realWithHeads E).pow.ne_zero _ _ ht'.1)
    have hm : (∃ k : ℤ, env "m" = k) ∨ 0 < env "f" := by
      have hm := hc (.or (.int (.var "m")) (.gt (.var "f") (.int 0))) (by simp [rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionPositiveArgument])
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.real, intValue?_eq_some_iff] using hm
    refine ⟨?_, .inl hx, .inl hx, hQ⟩
    rcases hm with ⟨k, hk⟩ | hf
    · rw [hk]
      exact (InterpretationLaws.realWithHeads E).pow.int_defined _ _ (mul_ne_zero hf0 hx.ne')
    · exact .inl (mul_pos hf hx)
  · intro env hc
    apply rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut_on_slit (InterpretationLawsNearPoint.realWithHeads E) root_defined_of_pow_defined_of_not_int_real env
    exact fun c h => hc c (List.mem_append_left _ h)

private theorem rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionPositiveArgument_applies_real :
    let r := rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionPositiveArgument
    let E : HeadInterpretation ℝ := HeadInterpretation.none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P oddHalfPowerRealSample c) ∧
      DefinedWithPowers I P oddHalfPowerRealSample (undefinedOnBranchCutsOf r.body r.offCutReal) ∧
      evalWithPowers I P oddHalfPowerRealSample r.body ≠ 0 := by
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩, ?_⟩
  all_goals
    simp only [rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionPositiveArgument, rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [oddHalfPowerRealSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_natCast,
      intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
