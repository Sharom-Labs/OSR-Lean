module

public import OSR.Toolkit.ArbitraryFactor

@[expose] public section

/-!
# A rule for constants holds for functions of `x`

In many of RUBI's rules expressions such as `u` and `v` may be any functions of `x`, and the
result contains them only inside its integrals.  Such a rule follows from the theorem for constants
(`OSR.Toolkit.ConstantsToFunctions`).  This file has the step for the whole statement of a rule:

* `IsFunctionVariant us r r'`: `r'` is the rule `r` with a function `u(x)` in place of each constant
  `u` of `us`;
* `holdsForAllExponentsWithHeads_real_of_constant_rule`, `holdsForAllExponentsWithHeads_complex_of_constant_rule`: `r'` holds if `r` does.  The
  conditions must not contain the variables `us`; over ℂ the rule may leave out branch cuts;
* `holdsForAllExponentsWithHeads_real_of_constants`, `holdsForAllExponentsWithHeads_complex_of_constants`: the same from a theorem that isn't
  the statement of a rule.  It is used where the rule for constants has a condition such as `v ≠ 0`
  that the rule for functions doesn't need.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- None of the variables `us` is in the condition. -/
def conditionWithoutVariables (us : List String) (c : Condition) : Bool :=
  us.all (conditionWithoutVariable · c)

section Expressions

variable {us : List String} {x : String}

theorem with_functions_eq_self {e : Expr} (h : withoutVariables us e = true) :
    e.withFunctions us x = e := by
  rw [without_variables_iff] at h
  induction e with
  | var n => simp [Expr.withFunctions, h n (by simp [Expr.varList])]
  | app1 o a ih => simp only [Expr.withFunctions, ih h]
  | app2 o a b iha ihb =>
    simp only [Expr.withFunctions, iha fun n hn => h n (List.mem_append_left _ hn),
      ihb fun n hn => h n (List.mem_append_right _ hn)]
  | pow a b iha ihb =>
    simp only [Expr.withFunctions, iha fun n hn => h n (List.mem_append_left _ hn),
      ihb fun n hn => h n (List.mem_append_right _ hn)]
  | cons a b iha ihb =>
    simp only [Expr.withFunctions, iha fun n hn => h n (List.mem_append_left _ hn),
      ihb fun n hn => h n (List.mem_append_right _ hn)]
  | head s a ih => simp only [Expr.withFunctions, ih h]
  | fn s a ih => simp only [Expr.withFunctions, ih h]
  | _ => rfl

theorem cut_away_with_functions {F : Expr} : ∀ {es : List Expr},
    es.all (withoutVariables us) = true →
      (undefinedOnBranchCutsOf F es).withFunctions us x = undefinedOnBranchCutsOf (F.withFunctions us x) es
  | [], _ => rfl
  | e :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [undefinedOnBranchCutsOf, Expr.withFunctions, cut_away_with_functions h.2, with_functions_eq_self h.1]

end Expressions

section Reading

variable {α : Type} [Field α] {I : FieldInterpretation α} {P : PowerExtension I} {us : List String}

/-- `undefinedOnBranchCutsOf F es` has a value where `F` and the square roots of all `es` have one. -/
theorem definedWithPowers_cut_away_iff {ρ : String → α} {F : Expr} : ∀ {es : List Expr},
    DefinedWithPowers I P ρ (undefinedOnBranchCutsOf F es) ↔
      DefinedWithPowers I P ρ F ∧ ∀ e ∈ es, DefinedWithPowers I P ρ (.pow e (.app2 .div (.int 1) (.int 2)))
  | [] => by simp [undefinedOnBranchCutsOf]
  | e :: es => by
    rw [List.forall_mem_cons]
    change (DefinedWithPowers I P ρ (undefinedOnBranchCutsOf F es) ∧ True ∧ _) ↔ _
    rw [definedWithPowers_cut_away_iff (es := es)]
    tauto

/-- A condition without the variables `us` doesn't depend on the values of the functions. -/
theorem conditionHoldsWithPowers_with_function_values_at_iff (s : α) (env : String → α) :
    ∀ {c : Condition}, conditionWithoutVariables us c = true →
      (ConditionHoldsWithPowers I P (withFunctionValuesAt I us s env) c ↔ ConditionHoldsWithPowers I P env c) := by
  have same : ∀ e : Expr, (∀ u ∈ us, withoutVariables [u] e = true) →
      evalWithPowers I P (withFunctionValuesAt I us s env) e = evalWithPowers I P env e ∧
        (DefinedWithPowers I P (withFunctionValuesAt I us s env) e ↔ DefinedWithPowers I P env e) := fun e h => by
    have h' : ∀ n ∈ e.varList, withFunctionValuesAt I us s env n = env n := fun n hn =>
      ite_eq_right fun hu => without_variables_singleton.1 (h n hu) hn
    exact ⟨evalWithPowers_congr I P e h', definedWithPowers_congr I P e h'⟩
  intro c
  induction c with
  | or c d ihc ihd =>
    intro h
    simp only [conditionWithoutVariables, conditionWithoutVariable, List.all_eq_true,
      Bool.and_eq_true] at h ihc ihd
    exact or_congr (ihc fun u hu => (h u hu).1) (ihd fun u hu => (h u hu).2)
  | pred s' y b a =>
    intro h
    simp only [conditionWithoutVariables, conditionWithoutVariable, List.all_eq_true, Bool.and_eq_true] at h
    exact conditionHoldsWithPowers_pred_congr
      (fun n hn => ite_eq_right fun hu => without_variables_singleton.1 (h n hu).1 hn)
      fun n hn => ite_eq_right fun hu => without_variables_singleton.1 (h n hu).2 hn
  | ne a b | gt a b | eq a b | ge a b =>
    intro h
    simp only [conditionWithoutVariables, conditionWithoutVariable, List.all_eq_true,
      Bool.and_eq_true] at h
    obtain ⟨h₁, h₂⟩ := same a fun u hu => (h u hu).1
    obtain ⟨h₃, h₄⟩ := same b fun u hu => (h u hu).2
    simp only [ConditionHoldsWithPowers, h₁, h₂, h₃, h₄]
  | int a | nint a | rat a | nrat a | defined a =>
    intro h
    simp only [conditionWithoutVariables, conditionWithoutVariable, List.all_eq_true] at h
    obtain ⟨h₁, h₂⟩ := same a h
    simp only [ConditionHoldsWithPowers, h₁, h₂]

end Reading

section Statement

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {us : List String} {x : String}

/-- `reductionHoldsForAllExponents_with_functions` for conditions without the variables `us`. -/
theorem reductionHoldsForAllExponents_with_functions_of_conditions {cs : List Condition} {F G : Expr}
    {ints : List (String × Expr)} (hok : constantsReplaceable us x F G ints = true)
    (hcs : cs.all (conditionWithoutVariables us) = true)
    (h : ReductionHoldsForAllExponents I P x cs F G ints) :
    ReductionHoldsForAllExponents I P x cs (F.withFunctions us x) G
      (ints.map fun i => (i.1, i.2.withFunctions us x)) :=
  reductionHoldsForAllExponents_with_functions hok (fun env hc t _ c hm =>
    (conditionHoldsWithPowers_with_function_values_at_iff t env (List.all_eq_true.1 hcs c hm)).2 (hc c hm)) h

/-- The points that a branch cut leaves out are still thin with functions for the constants. -/
theorem cut_thin_with_functions {cs : List Condition} {F G : Expr} {ints : List (String × Expr)}
    {es : List Expr} (hok : constantsReplaceable us x F G ints = true)
    (hcs : cs.all (conditionWithoutVariables us) = true)
    (hes : es.all (withoutVariables us) = true) (h : BranchCutsAreThin I P x cs F es) :
    BranchCutsAreThin I P x cs (F.withFunctions us x) es := by
  simp only [constantsReplaceable, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at hok
  obtain ⟨⟨⟨⟨hx, hm⟩, hb⟩, -⟩, -⟩ := hok
  intro env hc t ht
  have h1 := eventually_definedWithPowers_with_function_values_at hx hm hb ht
  refine ((h (withFunctionValuesAt I us t env) (fun c hm => (conditionHoldsWithPowers_with_function_values_at_iff t env
    (List.all_eq_true.1 hcs c hm)).2 (hc c hm)) t h1).and_eventually
      ht.eventually_nhds).mono fun s hs => ?_
  filter_upwards [hs.1, hs.2] with v hv hv'
  rw [definedWithPowers_cut_away_iff] at hv ⊢
  refine ⟨hv', fun e he => (definedWithPowers_congr I P _ fun n hn => ?_).1 (hv.2 e he)⟩
  have hn' : n ∈ e.varList := by simpa [Expr.varList] using hn
  have hu := without_variables_iff.1 (List.all_eq_true.1 hes e he) n hn'
  simp [Function.update_apply, withFunctionValuesAt, hu]

end Statement

section Rules

variable {us : List String} {r r' : CalculusRule} {hs : List HeadSemantics}

/-- What has to be checked about a rule with the constants `us`. -/
def constantsReplaceableInRule (us : List String) (r : CalculusRule) : Bool :=
  decide (r.shape = .antiderivRec) && r.excluded.isEmpty && r.offCutReal.isEmpty &&
    r.conditions.all (conditionWithoutVariables us) &&
    r.offCutComplex.all (withoutVariables us) &&
    constantsReplaceable us r.x r.body r.result r.integrals &&
    constantsReplaceable us r.x (undefinedOnBranchCutsOf r.body r.offCutComplex) r.result r.integrals

/-- `r'` is the rule `r` with the function `u(x)` in place of each constant `u` of `us`. -/
structure IsFunctionVariant (us : List String) (r r' : CalculusRule) : Prop where
  shape : r'.shape = r.shape := by rfl
  x : r'.x = r.x := by rfl
  body : r'.body = r.body.withFunctions us r.x := by rfl
  result : r'.result = r.result := by rfl
  integrals : r'.integrals = r.integrals.map fun i => (i.1, i.2.withFunctions us r.x) := by rfl
  conditions : r'.conditions = r.conditions := by rfl
  excluded : r'.excluded = r.excluded := by rfl
  offCutReal : r'.offCutReal = r.offCutReal := by rfl
  offCutComplex : r'.offCutComplex = r.offCutComplex := by rfl

theorem holdsAwayFromExcludedPointsWithPowers_of_constant_rule {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} {F : Expr} (hs : r.shape = .antiderivRec) (hx : r.excluded = [])
    (hcs : r.conditions.all (conditionWithoutVariables us) = true)
    (hok : constantsReplaceable us r.x F r.result r.integrals = true)
    (hv : IsFunctionVariant us r r') (h : { r with body := F }.HoldsAwayFromExcludedPointsWithPowers I P) :
    { r' with body := F.withFunctions us r.x }.HoldsAwayFromExcludedPointsWithPowers I P := by
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hx, CalculusRule.HoldsForIntegrandWithPowers, hs] at h
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hv.excluded, hx, CalculusRule.HoldsForIntegrandWithPowers, hv.shape, hs, hv.x,
    hv.conditions, hv.result, hv.integrals]
  exact reductionHoldsForAllExponents_with_functions_of_conditions hok hcs h

/-- **A rule for constants over ℝ gives the rule for functions of `x` in their place.** -/
theorem holdsForAllExponentsWithHeads_real_of_constant_rule (hr : constantsReplaceableInRule us r = true)
    (hv : IsFunctionVariant us r r') (h : r.HoldsForAllExponentsWithHeads hs .real) : r'.HoldsForAllExponentsWithHeads hs .real := by
  simp only [constantsReplaceableInRule, Bool.and_eq_true, decide_eq_true_eq,
    List.isEmpty_iff] at hr
  obtain ⟨⟨⟨⟨⟨⟨hs, hx⟩, hR⟩, hcs⟩, -⟩, hok⟩, -⟩ := hr
  refine ⟨h.1, fun E hE => ?_⟩
  have h' := h.2 E hE
  rw [hR] at h'
  have key := holdsAwayFromExcludedPointsWithPowers_of_constant_rule (F := r.body) hs hx hcs hok hv h'
  rw [← hv.body] at key
  rw [hv.offCutReal, hR]
  exact key

/-- **A rule for constants over ℂ gives the rule for functions of `x` in their place.** -/
theorem holdsForAllExponentsWithHeads_complex_of_constant_rule (hr : constantsReplaceableInRule us r = true)
    (hv : IsFunctionVariant us r r') (h : r.HoldsForAllExponentsWithHeads hs .complex) : r'.HoldsForAllExponentsWithHeads hs .complex := by
  simp only [constantsReplaceableInRule, Bool.and_eq_true, decide_eq_true_eq,
    List.isEmpty_iff] at hr
  obtain ⟨⟨⟨⟨⟨⟨hs, hx⟩, -⟩, hcs⟩, hes⟩, hok⟩, hcut⟩ := hr
  refine ⟨h.1, fun E hE => ?_⟩
  have h' := h.2 E hE
  rw [hv.offCutComplex]
  rcases he : r.offCutComplex with _ | ⟨e, es⟩
  · rw [he] at h'
    have key := holdsAwayFromExcludedPointsWithPowers_of_constant_rule (F := r.body) hs hx hcs hok hv h'
    rwa [← hv.body] at key
  · rw [he] at h' hes hcut
    refine ⟨?_, ?_⟩
    · rw [hv.x, hv.conditions, hv.body]
      exact cut_thin_with_functions hok hcs hes h'.1
    · have key := holdsAwayFromExcludedPointsWithPowers_of_constant_rule hs hx hcs hcut hv h'.2
      rwa [cut_away_with_functions hes, ← hv.body] at key

/-- `r'` is the rule for the integrand `F` and the new integrals `ints`, with the function `u(x)` in
place of each variable `u` of `us`. -/
structure IsRuleForFunctions (us : List String) (F : Expr) (ints : List (String × Expr))
    (r' : CalculusRule) : Prop where
  shape : r'.shape = .antiderivRec := by rfl
  body : r'.body = F.withFunctions us r'.x := by rfl
  integrals : r'.integrals = ints.map fun i => (i.1, i.2.withFunctions us r'.x) := by rfl
  excluded : r'.excluded = [] := by rfl
  offCutReal : r'.offCutReal = [] := by rfl
  offCutComplex : r'.offCutComplex = [] := by rfl

theorem holdsAwayFromExcludedPointsWithPowers_of_constants {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} {F : Expr} {ints : List (String × Expr)}
    (hok : constantsReplaceable us r'.x F r'.result ints = true)
    (hcs : r'.conditions.all (conditionWithoutVariables us) = true)
    (hv : IsRuleForFunctions us F ints r')
    (h : ReductionHoldsForAllExponents I P r'.x r'.conditions F r'.result ints) : r'.HoldsAwayFromExcludedPointsWithPowers I P := by
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hv.excluded, CalculusRule.HoldsForIntegrandWithPowers, hv.shape]
  rw [hv.body, hv.integrals]
  exact reductionHoldsForAllExponents_with_functions_of_conditions hok hcs h

/-- **A theorem for constants over ℝ gives the rule for functions of `x` in their place.** -/
theorem holdsForAllExponentsWithHeads_real_of_constants {F : Expr} {ints : List (String × Expr)}
    (hok : constantsReplaceable us r'.x F r'.result ints = true)
    (hcs : r'.conditions.all (conditionWithoutVariables us) = true)
    (hv : IsRuleForFunctions us F ints r')
    (h : ∀ E : HeadInterpretation ℝ, ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) r'.x
      r'.conditions F r'.result ints) : r'.HoldsForAllExponentsWithHeads [] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  rw [hv.offCutReal]
  exact holdsAwayFromExcludedPointsWithPowers_of_constants hok hcs hv (h E)

/-- **A theorem for constants over ℂ gives the rule for functions of `x` in their place.** -/
theorem holdsForAllExponentsWithHeads_complex_of_constants {F : Expr} {ints : List (String × Expr)}
    (hok : constantsReplaceable us r'.x F r'.result ints = true)
    (hcs : r'.conditions.all (conditionWithoutVariables us) = true)
    (hv : IsRuleForFunctions us F ints r')
    (h : ∀ E : HeadInterpretation ℂ, ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) r'.x
      r'.conditions F r'.result ints) : r'.HoldsForAllExponentsWithHeads [] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  rw [hv.offCutComplex]
  exact holdsAwayFromExcludedPointsWithPowers_of_constants hok hcs hv (h E)

end Rules

end OSR.Toolkit
