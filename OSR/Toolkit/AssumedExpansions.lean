module

public import OSR.Toolkit.RewrittenFunctions

@[expose] public section

/-!
# Rules that assume a right expansion of the integrand

RUBI's `∫ F dx = ∫ ExpandIntegrand[F, x] dx` doesn't say what the expansion is, if it depends on the
case.  Such a rule is stated with a function `expansion(x)` in the integral, and with the condition
`osr1#rewrites[F, expansion(x)]`: near every point near which `F` is defined, `expansion(x)` is
defined and has the value of `F`.  So the rule holds for every right expansion, and it says nothing
for a wrong one.  RUBI's step from `F` to the expansion isn't proved by this: it has to be
checked for each integral.  So these rules have a status of their own and don't count as proved.

* `expansionCondition F`: this condition;
* `reductionHoldsForAllExponents_of_eventually_same_value`: `∫ F dx = ∫ H dx` if `H` has the values of `F`;
* `reductionHoldsForAllExponents_of_rewrites`: `∫ F dx = ∫ G dx` if `F` can be written as `G`;
* `IsAssumedExpansion r`: the rule `r` has this form;
* `holdsForAllExponentsWithHeads_real_of_assumed_expansion`, `holdsForAllExponentsWithHeads_complex_of_assumed_expansion`: `r` holds.
-/

namespace OSR

/-- The function `expansion(x)`. -/
def Expr.expansion : Expr := .fn "expansion" (.cons (.var "x") .nil)

end OSR

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `osr1#rewrites[F, expansion(x)]`. -/
def expansionCondition (F : Expr) : Condition :=
  .pred Heads.rewritesSymbol "x" (.cons F (.cons .expansion .nil)) .nil

section Statement

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `∫ F dx = ∫ H dx` if, near every point near which `F` is defined, `H` is defined and has the
value of `F`. -/
theorem reductionHoldsForAllExponents_of_eventually_same_value {x n : String} (hn : n ≠ x) {cs : List Condition}
    {F H : Expr}
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F) →
        ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) H ∧
          evalWithPowers I P (Function.update env x v) H = evalWithPowers I P (Function.update env x v) F) :
    ReductionHoldsForAllExponents I P x cs F (.var n) [(n, H)] := by
  intro env hc t hF
  have key := h env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨.of_forall fun _ => trivial, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hi
    exact key.mono fun _ hv => hv.1
  · have h₁ := hΦ _ List.mem_cons_self
    rw [← key.self_of_nhds.2]
    refine h₁.congr_of_eventuallyEq (.of_forall fun v => ?_)
    simp [evalWithPowers, assignmentWithIntegralValues, Function.update_of_ne hn]

/-- **`∫ F dx = ∫ G dx`** if `osr1#rewrites[F, G]` is one of the conditions. -/
theorem reductionHoldsForAllExponents_of_rewrites (hR : ReadsRewrites I) {x n : String} (hn : n ≠ x)
    {cs : List Condition} {F G : Expr}
    (h : .pred Heads.rewritesSymbol x (.cons F (.cons G .nil)) .nil ∈ cs) :
    ReductionHoldsForAllExponents I P x cs F (.var n) [(n, G)] := by
  refine reductionHoldsForAllExponents_of_eventually_same_value hn fun env hc t hF => ?_
  have h₀ : ConditionHoldsWithPowers I P env (.pred Heads.rewritesSymbol x (.cons F (.cons G .nil)) .nil) := hc _ h
  exact (hR _ _ h₀.2.2 t hF).mono fun _ hv => ⟨hv.1, hv.2.symm⟩

end Statement

/-- The rule `r` is `∫ F dx = ∫ expansion(x) dx` with the condition that `F` can be written as
`expansion(x)`, and with no other condition. -/
structure IsAssumedExpansion (r : CalculusRule) : Prop where
  shape : r.shape = .antiderivRec := by rfl
  x : r.x = "x" := by rfl
  result : r.result = .var "I1" := by rfl
  integrals : r.integrals = [("I1", .expansion)] := by rfl
  conditions : r.conditions = [expansionCondition r.body] := by rfl
  excluded : r.excluded = [] := by rfl
  offCutReal : r.offCutReal = [] := by rfl
  offCutComplex : r.offCutComplex = [] := by rfl

variable {r : CalculusRule}

theorem holdsAwayFromExcludedPointsWithPowers_of_assumed_expansion {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (hR : ReadsRewrites I) (hr : IsAssumedExpansion r) : r.HoldsAwayFromExcludedPointsWithPowers I P := by
  have h : ReductionHoldsForAllExponents I P "x" [expansionCondition r.body] r.body (.var "I1")
      [("I1", .expansion)] :=
    reductionHoldsForAllExponents_of_rewrites hR (by decide) List.mem_cons_self
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hr.excluded, CalculusRule.HoldsForIntegrandWithPowers, hr.shape, hr.x, hr.result]
  rw [hr.integrals, hr.conditions]
  exact h

/-- **A rule that assumes a right expansion holds over ℝ.** -/
theorem holdsForAllExponentsWithHeads_real_of_assumed_expansion (hr : IsAssumedExpansion r) :
    r.HoldsForAllExponentsWithHeads [Heads.rewrites] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.rewrites], fun E hE => ?_⟩
  rw [hr.offCutReal]
  exact holdsAwayFromExcludedPointsWithPowers_of_assumed_expansion (reads_rewrites_real List.mem_cons_self hE) hr

/-- **A rule that assumes a right expansion holds over ℂ.** -/
theorem holdsForAllExponentsWithHeads_complex_of_assumed_expansion (hr : IsAssumedExpansion r) :
    r.HoldsForAllExponentsWithHeads [Heads.rewrites] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.rewrites], fun E hE => ?_⟩
  rw [hr.offCutComplex]
  exact holdsAwayFromExcludedPointsWithPowers_of_assumed_expansion (reads_rewrites_complex List.mem_cons_self hE) hr

end OSR.Toolkit
