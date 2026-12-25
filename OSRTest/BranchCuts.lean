module

public import OSR.HeadSemantics
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.Core.Decide
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.PowersOfSquares

public meta import OSR.Core.Calculus -- shake: keep
public meta import OSR.Core.Decide -- shake: keep
public meta import OSR.Core.Expr -- shake: keep
public meta import OSR.Core.Rule -- shake: keep

@[expose] public section

/-!
# Branch cuts: a worked rule and must-fail tests

`∫ x⁻¹ dx = ln(x)`: the integrand has a value for `x < 0`.  There `ln(x)` has no value over ℝ, and
over ℂ no derivative on its branch cut.

1. With no branch cut the statement is the ordinary one, by definition.
2. The rule is false over ℝ as it stands.
3. With `offCutReal := [x]` and `offCutComplex := [x]` it is proved over ℝ and over ℂ.
4. Must fail: a result that is wrong off the cut is refuted.
5. Must fail: an exclusion that covers everything, in either domain.
6. Must fail: over ℂ an exclusion that covers an open region, whether for one choice of the
   parameters (`c + d x` without `d ≠ 0`), or for part of the plane (`|x| - 1`).
7. Must fail: well-formedness refuses a branch cut without the bound variable, with an unknown
   variable, or in a derivative rule; and a rule with branch cuts is not v1.
8. `Cond.defined a` says that `a` has a value, and is not `true`: it fails for `1/0`, and it is
   exported with a symbol of its own.
-/

namespace OSRTest.BranchCuts

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev x : Expr := .var "x"
/-- `c + d x`. -/
abbrev u : Expr := .app2 .add (.var "c") (.app2 .mul (.var "d") x)
/-- `1/x`. -/
abbrev f : Expr := .app2 .div (.int 1) x

/-- `∫ 1/x dx = result`. -/
@[simp] def rule (result : Expr) (cs : List Condition) (es : List Expr) : CalculusRule where
  id := "branch-cuts-test"
  shape := .antideriv
  x := "x"
  body := f
  result := result
  conditions := cs
  independent := ["c", "d"]
  offCutReal := es
  offCutComplex := es
  priority := 0
  description := "branch cuts test"
  provenance := provenanceFromCalculusRulesAndRubi "branch-cuts-test"

/-! ## 1. No branch cut -/

example (E : HeadInterpretation ℝ) (G : Expr) (cs : List Condition) :
    (rule G cs []).HoldsOffBranchCutsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (BranchCutsLeaveAPoint _ (PowerExtension.realWithHeads E)) (rule G cs []).offCutReal =
    AntiderivativeHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" cs f G := rfl

/-! ## 2 and 3. The exclusion is needed and enough -/

theorem without_refuted : ¬ (rule (.app1 .ln x) [] []).HoldsForAllExponentsWithHeads [] .real := by
  rintro ⟨-, h⟩
  have h1 := ((h HeadInterpretation.none (by simp [HeadInterpretation.Admits])) (fun _ => 0) (by simp [rule]) (-1 : ℝ)
    ((eventually_ne_nhds (by norm_num)).mono fun v (hv : v ≠ 0) => by
      simpa [rule, DefinedWithPowers, evalWithPowers] using hv)).1.self_of_nhds
  have h2 : (0 : ℝ) < -1 := by simpa [rule, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using h1
  norm_num at h2

theorem with_real : (rule (.app1 .ln x) [] [x]).HoldsForAllExponentsWithHeads [] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ⟨fun env _ _ => ⟨1, ?_⟩, fun env _ t ht => ?_⟩⟩
  · filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with v hv
    exact (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨by simpa [DefinedWithPowers, evalWithPowers] using hv.ne',
      by simpa [DefinedWithPowers, evalWithPowers] using hv⟩
  · have hp : ∀ᶠ v in 𝓝 t, 0 < v := ht.mono fun v hv => by
      simpa [DefinedWithPowers, evalWithPowers, CalculusRule.awayFromBranchCuts] using ((definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hv).2 x (by simp)
    refine ⟨hp.mono fun v hv => ⟨trivial, by
      simpa [evalWithPowers, CalculusRule.awayFromBranchCuts, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using hv⟩, ?_⟩
    simp only [CalculusRule.awayFromBranchCuts, evalWithPowers_undefinedOnBranchCutsOf]
    simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using Real.hasDerivAt_log hp.self_of_nhds.ne'

theorem with_complex : (rule (.app1 .ln x) [] [x]).HoldsForAllExponentsWithHeads [] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ⟨branchCutsAreThin_of_hasNonzeroDerivativeNear fun env _ t _ e he => ?_,
    fun env _ t ht => ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, (HasNonzeroDerivativeNear.var t).congr fun v => by simp [evalWithPowers]⟩
  · have hp : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := ht.mono fun v hv => by
      simpa [DefinedWithPowers, evalWithPowers, CalculusRule.awayFromBranchCuts] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2 x (by simp)
    refine ⟨hp.mono fun v hv => ⟨trivial, by
      simpa [evalWithPowers, CalculusRule.awayFromBranchCuts, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] using
        Complex.slitPlane_ne_zero hv⟩, ?_⟩
    simp only [CalculusRule.awayFromBranchCuts, evalWithPowers_undefinedOnBranchCutsOf]
    simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] using Complex.hasDerivAt_log hp.self_of_nhds

/-! ## 4. Must fail: wrong off the cut -/

theorem wrong_refuted :
    ¬ (rule (.app2 .mul (.int 2) (.app1 .ln x)) [] [x]).HoldsForAllExponentsWithHeads [] .real := by
  rintro ⟨-, h⟩
  have h1 := ((h HeadInterpretation.none (by simp [HeadInterpretation.Admits])).2 (fun _ => 0) (by simp [rule, CalculusRule.awayFromBranchCuts])
    (1 : ℝ) (by
      filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with v hv
      exact (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨by
          simpa [DefinedWithPowers, evalWithPowers, CalculusRule.awayFromBranchCuts] using hv.ne',
        by simpa [DefinedWithPowers, evalWithPowers, CalculusRule.awayFromBranchCuts] using hv⟩)).2
  simp only [CalculusRule.awayFromBranchCuts, evalWithPowers_undefinedOnBranchCutsOf] at h1
  have h2 : HasDerivAt (fun v : ℝ => 2 * Real.log v) 1 1 := by
    simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using h1
  have := h2.unique (((Real.hasDerivAt_log one_ne_zero)).const_mul 2)
  norm_num at this

/-! ## 5. Must fail: an exclusion that covers everything -/

theorem everything_real (G : Expr) : ¬ (rule G [] [.app2 .sub x x]).HoldsForAllExponentsWithHeads [] .real := by
  rintro ⟨-, h⟩
  obtain ⟨s, hs⟩ := (h HeadInterpretation.none (by simp [HeadInterpretation.Admits])).1 (fun _ => 0) (by simp [rule])
    ⟨1, (eventually_ne_nhds one_ne_zero).mono fun v (hv : v ≠ 0) => by
      simpa [rule, DefinedWithPowers, evalWithPowers] using hv⟩
  have := ((definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hs.self_of_nhds).2 (.app2 .sub x x) (by simp)
  simp [evalWithPowers] at this

/-- A `BranchCutsAreThin` that leaves nothing near `t` fails. -/
theorem region_refuted {G : Expr} {cs : List Condition} {e : Expr} {env : String → ℂ} {t : ℂ}
    (hc : ∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation HeadInterpretation.none) (PowerExtension.complexWithHeads HeadInterpretation.none) env c)
    (ht : t ≠ 0) (he : ∀ᶠ v in 𝓝 t, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation HeadInterpretation.none)
      (PowerExtension.complexWithHeads HeadInterpretation.none) (Function.update env "x" v) e ∉ Complex.slitPlane) :
    ¬ (rule G cs [e]).HoldsForAllExponentsWithHeads [] .complex := by
  rintro ⟨-, h⟩
  obtain ⟨s, hs, hs'⟩ := ((h HeadInterpretation.none (by simp [HeadInterpretation.Admits])).1 env hc t
    ((eventually_ne_nhds ht).mono fun v (hv : v ≠ 0) => by
      simpa [rule, DefinedWithPowers, evalWithPowers] using hv)).and_eventually he |>.exists
  exact hs' (((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hs.self_of_nhds).2 e (by simp)).2

theorem everything_complex (G : Expr) : ¬ (rule G [] [.app2 .sub x x]).HoldsForAllExponentsWithHeads [] .complex :=
  region_refuted (env := fun _ => 0) (by simp) one_ne_zero (.of_forall fun v => by simp [evalWithPowers])

/-! ## 6. Must fail: an exclusion that covers an open region over ℂ -/

/-- Without `d ≠ 0`, `c = d = 0` would exclude every point. -/
theorem parameters_refuted (G : Expr) : ¬ (rule G [] [u]).HoldsForAllExponentsWithHeads [] .complex :=
  region_refuted (env := fun _ => 0) (by simp) one_ne_zero (.of_forall fun v => by simp [evalWithPowers])

/-- `|x| - 1` is `0` or a negative real number in the unit disk. -/
theorem disk_refuted (G : Expr) :
    ¬ (rule G [] [.app2 .sub (.app1 .abs x) (.int 1)]).HoldsForAllExponentsWithHeads [] .complex := by
  refine region_refuted (env := fun _ => 0) (t := 1 / 2) (by simp) (by norm_num) ?_
  have h : ∀ᶠ v : ℂ in 𝓝 (1 / 2), ‖v‖ < 1 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by norm_num)
  filter_upwards [h] with v hv
  simp only [evalWithPowers, Function.update_self, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  rintro (h | h)
  · simp at h; linarith
  · simp at h

/-! ## 7. Must fail: well-formedness -/

#guard (rule (.app1 .ln x) [] [x]).branchCutsWellFormed
#guard (rule (.app1 .ln x) [] []).branchCutsWellFormed
#guard !(rule (.app1 .ln x) [] [.var "c"]).branchCutsWellFormed
#guard !(rule (.app1 .ln x) [] [.app2 .add (.var "q") x]).branchCutsWellFormed
#guard !{ rule (.app1 .ln x) [] [x] with shape := .deriv }.branchCutsWellFormed
#guard (rule (.app1 .ln x) [] []).isV1
#guard !(rule (.app1 .ln x) [] [x]).isV1

/-! ## 8. `Condition.defined` -/

/-- `1/a`. -/
abbrev inv : Expr := .app2 .div (.int 1) (.var "a")

theorem defined_iff (E : HeadInterpretation ℝ) (env : String → ℝ) :
    ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.defined inv) ↔ env "a" ≠ 0 := by
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]

#guard (Condition.defined (.app2 .div (.int 1) (.int 2))).decide? == some true
#guard (Condition.defined (.app2 .div (.int 1) (.int 0))).decide? == none
#guard (Condition.defined inv).symbols.contains ⟨"osr1", "defined"⟩
#guard !(Condition.defined inv).isV1

end OSRTest.BranchCuts
