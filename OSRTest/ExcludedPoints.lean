module

public import OSR.HeadSemantics
import OSR.Toolkit.ExcludedPoints

public meta import OSR.Core.Calculus -- shake: keep
public meta import OSR.Core.Expr -- shake: keep

@[expose] public section

/-!
# Excluded points: a worked rule and must-fail tests

`∫ u dx = ∫ u²/u dx` with `u = c + d x`: the residual integrand has no value where `u = 0`.

1. With no excluded points the statement is the ordinary one, by definition.
2. The rule is false as it stands: at `u = 0` its residual integrand is not defined.
3. With `excluded := [c + d x]` and the condition `d ≠ 0` it is proved over ℝ and ℂ.
4. Must fail: a result that is wrong away from the excluded point is refuted.
5. Must fail: an exclusion that can hide everything is refuted, whether by a parameter
   (`c + d x` without `d ≠ 0`), or outright (`x - x`).
6. Must fail: well-formedness refuses an exclusion without the bound variable, with an unknown
   variable, or in a derivative rule; and a rule with excluded points is not v1, so the exporter
   refuses its v1 statement, which ignores them.
-/

namespace OSRTest.ExcludedPoints

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev x : Expr := .var "x"
/-- `c + d x`. -/
abbrev u : Expr := .app2 .add (.var "c") (.app2 .mul (.var "d") x)
/-- `u²/u`. -/
abbrev h : Expr := .app2 .div (.app2 .mul u u) u

/-- `∫ body dx = result`, with `I1 = ∫ H dx`. -/
@[simp] def rule (result : Expr) (cs : List Condition) (es : List Expr) : CalculusRule where
  id := "excluded-points-test"
  shape := .antiderivRec
  x := "x"
  body := u
  result := result
  conditions := cs
  integrals := [("I1", h)]
  independent := ["c", "d"]
  excluded := es
  priority := 0
  description := "excluded points test"
  provenance := provenanceFromCalculusRulesAndRubi "excluded-points-test"

abbrev dNe : Condition := .ne (.var "d") (.int 0)

/-! ## 1. No excluded points -/

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

example (I : FieldInterpretation 𝕜) (P : PowerExtension I) (G : Expr) (cs : List Condition) :
    (rule G cs []).HoldsAwayFromExcludedPointsWithPowers I P = ReductionHoldsForAllExponents I P "x" cs u G [("I1", h)] := rfl

example (I : FieldInterpretation 𝕜) (G : Expr) (cs : List Condition) :
    (rule G cs []).HoldsAwayFromExcludedPoints I = ReductionHolds I "x" cs u G [("I1", h)] := rfl

/-! ## 2 and 3. The exclusion is needed and enough -/

/-- `d = 1`, the other variables `0`. -/
def env1 : String → 𝕜 := fun n => if n = "d" then 1 else 0

theorem without_refuted (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ¬ (rule (.var "I1") [dNe] []).HoldsAwayFromExcludedPointsWithPowers I P := by
  intro h
  have h1 := ((h env1 (by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env1]) 0
    (.of_forall fun v => by simp [DefinedWithPowers])).1 ("I1", ExcludedPoints.h) (by simp)).self_of_nhds
  simp [DefinedWithPowers, evalWithPowers, env1] at h1

theorem isolated (I : FieldInterpretation 𝕜) (P : PowerExtension I) (F : Expr) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" [dNe] F [u] := by
  intro env hc t _ e he
  obtain rfl := List.mem_singleton.1 he
  have hd : env "d" ≠ 0 := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc dNe (by simp)
  simpa [DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "c") hd t

theorem with_holds (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    (rule (.var "I1") [dNe] [u]).HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨isolated I P u, reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env _ t hF => ⟨fun i hi => ?_, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hi
    exact hF.mono fun v hv => ⟨⟨hv.1, hv.1⟩, hv.2 u (by simp)⟩
  · intro Φ hΦ
    refine ⟨.of_forall fun v => trivial, ?_⟩
    have hu : evalWithPowers I P (Function.update env "x" t) u ≠ 0 :=
      (hF.self_of_nhds.2 u (by simp)).2
    have hv : evalWithPowers I P (Function.update env "x" t) ExcludedPoints.h =
        evalWithPowers I P (Function.update env "x" t) u := mul_div_cancel_right₀ _ hu
    have h := hΦ ("I1", ExcludedPoints.h) (by simp)
    rw [show (rule (.var "I1") [dNe] [u]).x = "x" from rfl, hv] at h
    exact h.congr_of_eventuallyEq (.of_forall fun v => by simp [evalWithPowers, assignmentWithIntegralValues])

theorem with_real : (rule (.var "I1") [dNe] [u]).HoldsForAllExponentsWithHeads [] .real :=
  ⟨by simp [AllHeadsHaveMeaning], fun _ _ => with_holds _ _⟩

theorem with_complex : (rule (.var "I1") [dNe] [u]).HoldsForAllExponentsWithHeads [] .complex :=
  ⟨by simp [AllHeadsHaveMeaning], fun _ _ => with_holds _ _⟩

/-! ## 4. Must fail: wrong away from the excluded point -/

theorem wrong_refuted :
    ¬ (rule (.app2 .mul (.int 2) (.var "I1")) [dNe] [u]).HoldsForAllExponentsWithHeads [] .real := by
  rintro ⟨-, h⟩
  have h := reductionHoldsForAllExponents_excludedExpressionsNonzero.1 (h HeadInterpretation.none (by simp [HeadInterpretation.Admits])).2
  have hne : ∀ᶠ v : ℝ in 𝓝 1, v ≠ 0 := eventually_ne_nhds one_ne_zero
  have h1 := (h env1 (by simp [rule, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env1]) (1 : ℝ)
    (hne.mono fun v hv => by simpa [rule, DefinedWithPowers, evalWithPowers, env1] using hv)).2
    (fun _ v => v) (by
      intro i hi
      obtain rfl := List.mem_singleton.1 hi
      simpa [rule, evalWithPowers, env1] using hasDerivAt_id' (1 : ℝ))
  have h2 : HasDerivAt (fun v : ℝ => 2 * v) 1 1 := by
    simpa [rule, evalWithPowers, assignmentWithIntegralValues, env1] using h1.2
  have := h2.unique (by simpa using (hasDerivAt_id' (1 : ℝ)).const_mul 2)
  norm_num at this

/-! ## 5. Must fail: an exclusion that hides a region -/

/-- Without `d ≠ 0`, `c = d = 0` would exclude every point. -/
theorem interior_refuted (I : FieldInterpretation 𝕜) (P : PowerExtension I) (G : Expr) :
    ¬ (rule G [] [u]).HoldsAwayFromExcludedPointsWithPowers I P := by
  rintro ⟨h, -⟩
  obtain ⟨v, hv⟩ := (h (fun _ => 0) (by simp [rule]) 0
    (.of_forall fun v => by simp [rule, DefinedWithPowers]) u (by simp)).exists
  simp [rule, evalWithPowers] at hv

/-- Excluding everything proves nothing, whatever the result. -/
theorem everything_refuted (I : FieldInterpretation 𝕜) (P : PowerExtension I) (G : Expr) (cs : List Condition)
    (env : String → 𝕜) (hc : ∀ c ∈ cs, ConditionHoldsWithPowers I P env c) :
    ¬ (rule G cs [.app2 .sub x x]).HoldsAwayFromExcludedPointsWithPowers I P := by
  rintro ⟨h, -⟩
  obtain ⟨v, hv⟩ := (h env hc 0
    (.of_forall fun v => by simp [rule, DefinedWithPowers]) (.app2 .sub x x) (by simp)).exists
  simp [evalWithPowers] at hv

/-! ## 6. Must fail: well-formedness -/

#guard (rule (.var "I1") [dNe] [u]).excludedPointsWellFormed
#guard (rule (.var "I1") [dNe] []).excludedPointsWellFormed
#guard !(rule (.var "I1") [dNe] [.var "c"]).excludedPointsWellFormed
#guard !(rule (.var "I1") [dNe] [.app2 .add (.var "q") x]).excludedPointsWellFormed
#guard !{ rule (.var "I1") [dNe] [u] with shape := .deriv }.excludedPointsWellFormed
#guard (rule (.var "I1") [dNe] []).isV1
#guard !(rule (.var "I1") [dNe] [u]).isV1

end OSRTest.ExcludedPoints
