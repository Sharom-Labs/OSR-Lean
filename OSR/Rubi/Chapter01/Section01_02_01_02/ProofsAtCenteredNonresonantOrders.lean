module

public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsAtConstantAffinePowers
public import OSR.Toolkit.CenteredQuadraticPrimitive
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Centered affine–quadratic primitives without degree assumptions

All three rules share the nonresonant primitive for the centered product. No
nonzero intercept or genuine quadratic-degree test is needed. The resonant
order uses logarithms on one real chart or two complex charts.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.CenteredPowerPrimitive Filter Topology

/-- Integrate the centered product without replacing either principal power. -/
def rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder : CalculusRule :=
  { rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder"
    shape := .antideriv
    integrals := []
    result := primitive
    conditions := cs }

theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder_holds_real :
    rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (holds InterpretationLaws.real)

theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder_holds_complex :
    rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredNonresonantOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds InterpretationLaws.complex)

/-- Integrate the centered product without replacing either principal power. -/
def rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder : CalculusRule :=
  { rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder"
    shape := .antideriv
    integrals := []
    result := primitive
    conditions := cs }

theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder_holds_real :
    rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (holds InterpretationLaws.real)

theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder_holds_complex :
    rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds InterpretationLaws.complex)

/-- Integrate the centered product without replacing either principal power. -/
def rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder : CalculusRule :=
  { rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder"
    shape := .antideriv
    integrals := []
    result := primitive
    conditions := cs }

theorem rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder_holds_real :
    rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (holds InterpretationLaws.real)

theorem rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder_holds_complex :
    rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds InterpretationLaws.complex)

private theorem scale_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem scale_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, intValue?_eq_some_iff, Function.update] $loc)

/-- The stationary and centered charts complement the original reduction. -/
theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction] .real := by
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 1 / 2 else if s = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env] at ⊢
  · filter_upwards [scale_real] with u hl
    read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, hl, hl.ne'] at ⊢
  · intro E _ env t ht
    have hr := ht.1 rootTest (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rootTest])
    have hp := ht.1 (.gt (z (-1)) p) (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hm := ht.1 (.gt (z 1) m) (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hm₀ := ht.1 (.gt m (z 0)) (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hi := ht.1 (.int (mul (z 2) p)) (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten])
    read_chart [rootTest, Int.cast_neg] at hr hp hm hm₀ hi
    have hp1 : env "p" + 1 ≠ 0 := by intro h; linarith
    have horder : env "m" + 2 * env "p" + 1 ≠ 0 := by intro h; linarith
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, he] at ⊢
    by_cases hc : env "b" * env "e" + -(2 * env "c" * env "d") = 0
    · refine ⟨rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, cs, rootTest, aligned, order, Int.cast_neg, hr, hc, he, horder] at ⊢
    · refine ⟨rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, Int.cast_neg, hr, hp, hm, hm₀, hi, he, hc, hp1] at ⊢

/-- The stationary and centered charts complement the original reduction. -/
theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction] .complex := by
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 1 / 2 else if s = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env] at ⊢
  · filter_upwards [scale_complex] with u hl
    read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, hl, Complex.slitPlane_ne_zero hl] at ⊢
  · intro E _ env t ht
    have hr := ht.1 rootTest (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rootTest])
    have hp := ht.1 (.gt (z (-1)) p) (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hm := ht.1 (.gt (z 1) m) (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hm₀ := ht.1 (.gt m (z 0)) (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hi := ht.1 (.int (mul (z 2) p)) (by simp [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten])
    read_chart [rootTest, Int.cast_neg] at hr hp hm hm₀ hi
    have hp1 : env "p" + 1 ≠ 0 := by
      intro hh
      have hh' := congrArg Complex.re hh
      norm_num at hh'
      linarith [hp.1]
    have horder : env "m" + 2 * env "p" + 1 ≠ 0 := by
      intro hh
      have hh' := congrArg Complex.re hh
      norm_num [Complex.mul_re] at hh'
      linarith [hp.1, hm.1]
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, he] at ⊢
    by_cases hc : env "b" * env "e" + -(2 * env "c" * env "d") = 0
    · refine ⟨rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, cs, rootTest, aligned, order, Int.cast_neg, hr, hc, he, horder] at ⊢
    · refine ⟨rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, Int.cast_neg, hr, hp, hm, hm₀, hi, he, hc, hp1] at ⊢

/-- Integrate the resonant centered source with a real logarithm on either sign. -/
def rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonantOrder : CalculusRule :=
  { rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonantOrder"
    shape := .antideriv
    integrals := []
    result := realPrimitive
    conditions := logConditions }

theorem rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonantOrder_holds_real :
    rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonantOrder.HoldsForAllExponents .real :=
  .of_off_all_cuts_real holds_real_log

/-- The stationary and centered charts complement the original reduction. -/
theorem rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonantOrder, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction] .real := by
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then -2 else if s = "p" then -(1 / 2) else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, env] at ⊢
  · filter_upwards [scale_real] with u hl
    read_chart [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, env, hl, hl.ne'] at ⊢
  · intro E _ env t ht
    have hr := ht.1 rootTest (by simp [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten, rootTest])
    have hm := ht.1 (.gt (z 0) m) (by simp [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hj := ht.1 (.ne (add (add m p) (z 1)) (z 0)) (by simp [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hi := ht.1 (.int (mul (z 2) p)) (by simp [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten])
    read_chart [rootTest, Int.cast_neg] at hr hm hj hi
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, he] at ⊢
    by_cases hc : env "b" * env "e" + -(2 * env "c" * env "d") = 0
    · by_cases horder : env "m" + 2 * env "p" + 1 = 0
      · refine ⟨rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonantOrder, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonantOrder, logConditions, rootTest, aligned, order, Int.cast_neg, hr, hc, he, horder] at ⊢
      · refine ⟨rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, cs, rootTest, aligned, order, Int.cast_neg, hr, hc, he, horder] at ⊢
    · refine ⟨rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, Int.cast_neg, hr, hm, hj, hi, he, hc] at ⊢

/-- The two local complex logarithms use the affine argument or its negative. -/
def centeredResonantLogChart (negative : Bool) (id : String) : CalculusRule :=
  let arg := if negative then mul (z (-1)) affine else affine
  { rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction with
    id := id
    shape := .antideriv
    integrals := []
    offCutComplex := [arg]
    result := mul logCoefficient (.app1 .ln arg)
    conditions := logConditions }

private theorem complex_chart_holds (negative : Bool) (id : String) :
    (centeredResonantLogChart negative id).HoldsForAllExponentsWithHeads [] .complex := by
  refine .of_off_all_cuts (by change (centeredResonantLogChart negative "").hasNoConstantBases = true; cases negative <;> decide) <|
    holdsOffAllCutsWithHeads_awayFromBranchCuts_result (by
      change (decide ((centeredResonantLogChart negative "").shape = .antideriv) &&
        satisfiesOffCutRequirements (centeredResonantLogChart negative "")) = true
      cases negative <;> decide)
      (by simp [AllHeadsHaveMeaning]) ?_ ?_
  · intro E _
    refine branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil fun env hc t hF => ?_
    cases negative <;>
      simp only [centeredResonantLogChart, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction,
        Bool.false_eq_true, ite_false, ite_true] at hc hF ⊢ <;>
      read_rule at hc ⊢
    · refine ⟨fun _ => env "e", hF.mono fun v _ => ⟨?_, hc.2.2.1⟩⟩
      simpa using ((hasDerivAt_id' v).const_mul (env "e")).const_add (env "d")
    · refine ⟨fun _ => -env "e", hF.mono fun v _ => ⟨?_, neg_ne_zero.mpr hc.2.2.1⟩⟩
      simpa only [neg_one_mul, mul_one, Pi.neg_def] using (((hasDerivAt_id' v).const_mul (env "e")).const_add (env "d")).neg
  · intro E _ env hc t hF hcut
    let K := PowerDerivativeLaws.complex
    have hTwo (u : ℂ) : (powerAwayFromLogCut E).pow u 2 = u ^ 2 := K.pow_two u
    have hInv (u : ℂ) : (powerAwayFromLogCut E).pow u (-1) = u⁻¹ := K.pow_neg_one u
    cases negative <;>
      simp only [centeredResonantLogChart, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction,
        Bool.false_eq_true, ite_false, ite_true, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        List.forall_mem_cons, List.not_mem_nil, List.mem_singleton, forall_eq, implies_true,
        Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
        Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
        Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_of_ne (by decide : "e" ≠ "x"),
        Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_of_ne (by decide : "p" ≠ "x"),
        hTwo, hInv, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, one_mul, true_and, and_true,
        Expr.closed, Expr.varList, List.isEmpty_cons, Bool.false_eq_true, false_and, false_or, neg_one_mul,
        complexAwayFromLogCut, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
        Complex.ofReal_zero] at hc hF hcut ⊢ <;>
      have he := hc.2.2.1 <;>
      have hr : env "c" * env "d"^2 - env "b" * env "d" * env "e" + env "a" * env "e"^2 = 0 := by
        linear_combination hc.1.2
    all_goals
      have ha : env "b" * env "e" - 2 * env "c" * env "d" = 0 := by linear_combination hc.2.1
      have hs := hc.2.2.2
      refine ⟨hF.and hcut |>.mono fun _ hv => ⟨⟨Or.inr (K.defined_neg_one he), hv.1⟩, hv.2⟩, ?_⟩
      obtain ⟨hm, _, hp⟩ := hF.self_of_nhds
      have hlog := (IsLogarithmOn.complex_away_from_log_cut E).deriv _ hcut.self_of_nhds
    · exact log_deriv K he hr ha hs hm hp hlog
    · have hlog' : HasDerivAt (fun w => (complexAwayFromLogCut E).ln (-w))
          (env "d" + env "e" * t)⁻¹ (env "d" + env "e" * t) := by
        let A := env "d" + env "e" * t
        have hlog₁ : HasDerivAt (complexAwayFromLogCut E).ln (-A)⁻¹ (-A) := by
          simpa only [A, neg_add_rev, add_comm] using hlog
        simpa only [inv_neg, neg_mul, mul_neg, mul_one, neg_neg, Function.comp_def] using
          hlog₁.comp A (hasDerivAt_neg A)
      exact log_deriv K he hr ha hs hm hp hlog'

/-- A local logarithm uses the affine factor. -/
def rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart : CalculusRule :=
  { centeredResonantLogChart false "integration.rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart" with
    legacyId := rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction.legacyId }

def rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart_holds_complex :
    rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart.heads .complex :=
  complex_chart_holds false _

/-- A local logarithm uses minus the affine factor. -/
def rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart : CalculusRule :=
  { centeredResonantLogChart true "integration.rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart" with
    legacyId := rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction.legacyId }

def rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart_holds_complex :
    rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart.heads .complex :=
  complex_chart_holds true _

/-- The stationary and centered charts complement the original reduction. -/
theorem rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction] .complex := by
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then -2 else if s = "p" then -(1 / 2) else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, env] at ⊢
  · filter_upwards [scale_complex] with u hl
    read_chart [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, env, hl, Complex.slitPlane_ne_zero hl] at ⊢
  · intro E _ env t ht
    have hr := ht.1 rootTest (by simp [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten, rootTest])
    have hm := ht.1 (.gt (z 0) m) (by simp [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hj := ht.1 (.ne (add (add m p) (z 1)) (z 0)) (by simp [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hi := ht.1 (.int (mul (z 2) p)) (by simp [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten])
    read_chart [rootTest, Int.cast_neg] at hr hm hj hi
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, he] at ⊢
    by_cases hc : env "b" * env "e" + -(2 * env "c" * env "d") = 0
    · by_cases horder : env "m" + 2 * env "p" + 1 = 0
      · have hBase : env "d" + env "e" * t ≠ 0 := by
          intro hz
          have hu := ht.2.self_of_nhds
          read_chart [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, hz, Complex.mem_slitPlane_iff] at hu
        have hcont : ContinuousAt (fun u : ℂ => env "d" + env "e" * u) t := by fun_prop
        by_cases hslit : env "d" + env "e" * t ∈ Complex.slitPlane
        · refine ⟨rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart, by simp, ?_, ?_⟩
          · read_chart [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart, centeredResonantLogChart, logConditions, rootTest, aligned, order,
              Int.cast_neg, hr, hc, he, horder] at ⊢
          · have hloc := hcont.eventually (Complex.isOpen_slitPlane.mem_nhds hslit)
            filter_upwards [ht.2, hloc] with u hu hs
            read_chart [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction] at hu
            read_chart [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart,
              centeredResonantLogChart, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, undefinedOnBranchCutsOf,
              undefinedAtZerosOf, Int.cast_neg, hs, Complex.slitPlane_ne_zero hs] at ⊢
            exact ⟨⟨Or.inl hs, hu.2⟩, Or.inr (Or.inl hs)⟩
        · have hslit' : -(env "d" + env "e" * t) ∈ Complex.slitPlane := by
            rw [Complex.mem_slitPlane_iff] at hslit ⊢
            push Not at hslit
            have hRe : (env "d" + env "e" * t).re ≠ 0 := fun h => hBase (Complex.ext h hslit.2)
            exact Or.inl (by simpa only [Complex.neg_re, neg_pos] using lt_of_le_of_ne hslit.1 hRe)
          refine ⟨rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart, by simp, ?_, ?_⟩
          · read_chart [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart, centeredResonantLogChart, logConditions, rootTest, aligned, order,
              Int.cast_neg, hr, hc, he, horder] at ⊢
          · have hloc := hcont.neg.eventually (Complex.isOpen_slitPlane.mem_nhds hslit')
            filter_upwards [ht.2, hloc] with u hu hs
            read_chart [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction] at hu
            read_chart [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart,
              centeredResonantLogChart, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, undefinedOnBranchCutsOf,
              undefinedAtZerosOf, Int.cast_neg, hs, Complex.slitPlane_ne_zero hs] at ⊢
            exact ⟨hu, Or.inr (Or.inl (by change -(env "d" + env "e" * u) ∈ Complex.slitPlane at hs; simpa only [neg_add_rev] using hs))⟩
      · refine ⟨rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, cs, rootTest, aligned, order, Int.cast_neg, hr, hc, he, horder] at ⊢
    · refine ⟨rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, Int.cast_neg, hr, hm, hj, hi, he, hc] at ⊢

end OSR.Rubi
