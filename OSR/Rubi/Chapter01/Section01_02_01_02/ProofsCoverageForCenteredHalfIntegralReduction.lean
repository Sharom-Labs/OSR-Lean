module

public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsAtCenteredQuadratics
public import OSR.Toolkit.CenteredQuadraticPrimitive
public import OSR.Toolkit.VariantCoverage
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsAtCenteredNonresonantOrders
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsReductionsReleaseRules024To030WithPowersOfLinearAndQuadratic -- shake: keep (the export discovers the ordinary case here)

@[expose] public section

/-! # The written half-integral quadratic reduction at a centered root

The two powers are not combined across a branch cut. The same centered
primitive as for the adjacent recurrences works away from order −1, and
local real and complex logarithms handle that order.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.CenteredPowerPrimitive Filter Topology

private theorem scale_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem scale_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

private theorem sample_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + 2 * v + v ^ 2 := by
  have h : ContinuousAt (fun v : ℝ => 1 + 2 * v + v ^ 2) 0 := by fun_prop
  exact h.eventually (lt_mem_nhds (by norm_num))

private theorem sample_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 0 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, intValue?_eq_some_iff, Function.update] $loc)

def rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder : CalculusRule :=
  { rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:29"
    shape := .antideriv
    integrals := []
    result := primitive
    conditions := cs }

theorem rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder_holds_real :
    rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder.HoldsForAllExponents .real :=
  rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder_holds_real

theorem rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder_holds_complex :
    rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder.HoldsForAllExponents .complex :=
  rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder_holds_complex

def rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonantOrder : CalculusRule :=
  { rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonantOrder"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:29"
    shape := .antideriv
    integrals := []
    result := realPrimitive
    conditions := logConditions }

theorem rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonantOrder_holds_real :
    rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonantOrder.HoldsForAllExponents .real :=
  rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonantOrder_holds_real

def rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart : CalculusRule :=
  { rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:29"
    shape := .antideriv
    integrals := []
    offCutComplex := [affine]
    result := mul logCoefficient (.app1 .ln (affine))
    conditions := logConditions }

def rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart_holds_complex :
    rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart.heads .complex :=
  rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart_holds_complex

def rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart : CalculusRule :=
  { rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:29"
    shape := .antideriv
    integrals := []
    offCutComplex := [mul (z (-1)) affine]
    result := mul logCoefficient (.app1 .ln (mul (z (-1)) affine))
    conditions := logConditions }

def rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart_holds_complex :
    rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart.heads .complex :=
  rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart_holds_complex

theorem rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted [] [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonantOrder, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction] .real := by
  let env : String → ℝ := fun s => if s = "p" then -(1 / 2) else if s = "m" then -1 else if s = "b" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro cond hc
    simp only [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> read_chart [env, Int.cast_neg] at ⊢
  · filter_upwards [sample_real, scale_real] with u hq hl
    read_chart [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction, env, hq, hl, hq.ne', hl.ne'] at ⊢
  · intro E _ env t ht
    have hr := ht.1 rootTest (by simp [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, rootTest])
    have hi := ht.1 (.int m) (by simp [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted])
    have hp := ht.1 (.eq (add m p) (mul (z (-3)) (.pow (z 2) (z (-1)))))
      (by simp [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, add, m, p, mul, z])
    have he := ht.1 (.ne e (z 0)) (by simp [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, e, v, z])
    read_chart [rootTest, Int.cast_neg, add, m, p, mul, z, e, v] at hr hi hp he
    by_cases hc : env "b" * env "e" + -(2 * env "c" * env "d") = 0
    · by_cases horder : env "m" + 2 * env "p" + 1 = 0
      · refine ⟨rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonantOrder, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonantOrder, logConditions, rootTest, aligned, order, Int.cast_neg, hr, hc, he, horder] at ⊢
      · refine ⟨rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, cs, rootTest, aligned, order, Int.cast_neg, hr, hc, he, horder] at ⊢
    · refine ⟨rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction, Int.cast_neg, hr, hi, hp, he, hc] at ⊢

theorem rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted [] [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction] .complex := by
  let env : String → ℂ := fun s => if s = "p" then -(1 / 2) else if s = "m" then -1 else if s = "b" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro cond hc
    simp only [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> read_chart [env, Int.cast_neg, Complex.cpow_neg_one, div_eq_mul_inv] at ⊢
  · filter_upwards [sample_complex, scale_complex] with u hq hl
    read_chart [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction, env, hq, hl, Complex.slitPlane_ne_zero hq, Complex.slitPlane_ne_zero hl] at ⊢
  · intro E _ env t ht
    have hr := ht.1 rootTest (by simp [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, rootTest])
    have hi := ht.1 (.int m) (by simp [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted])
    have hp := ht.1 (.eq (add m p) (mul (z (-3)) (.pow (z 2) (z (-1)))))
      (by simp [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, add, m, p, mul, z])
    have he := ht.1 (.ne e (z 0)) (by simp [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, e, v, z])
    read_chart [rootTest, Int.cast_neg, add, m, p, mul, z, e, v] at hr hi hp he
    by_cases hc : env "b" * env "e" + -(2 * env "c" * env "d") = 0
    · by_cases horder : env "m" + 2 * env "p" + 1 = 0
      · have hBase : env "d" + env "e" * t ≠ 0 := by
          intro hz
          have hu := ht.2.self_of_nhds
          read_chart [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction, hz, Complex.mem_slitPlane_iff] at hu
        have hcont : ContinuousAt (fun u : ℂ => env "d" + env "e" * u) t := by fun_prop
        by_cases hslit : env "d" + env "e" * t ∈ Complex.slitPlane
        · refine ⟨rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart, by simp, ?_, ?_⟩
          · read_chart [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart, centeredResonantLogChart, logConditions, rootTest, aligned, order,
              Int.cast_neg, hr, hc, he, horder] at ⊢
          · have hloc := hcont.eventually (Complex.isOpen_slitPlane.mem_nhds hslit)
            filter_upwards [ht.2, hloc] with u hu hs
            read_chart [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction] at hu
            read_chart [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnPositiveLogChart,
              centeredResonantLogChart, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction, undefinedOnBranchCutsOf,
              undefinedAtZerosOf, Int.cast_neg, hs, Complex.slitPlane_ne_zero hs] at ⊢
            exact ⟨⟨Or.inl hs, hu.2⟩, Or.inr (Or.inl hs)⟩
        · have hslit' : -(env "d" + env "e" * t) ∈ Complex.slitPlane := by
            rw [Complex.mem_slitPlane_iff] at hslit ⊢
            push Not at hslit
            have hRe : (env "d" + env "e" * t).re ≠ 0 := fun h => hBase (Complex.ext h hslit.2)
            exact Or.inl (by simpa only [Complex.neg_re, neg_pos] using lt_of_le_of_ne hslit.1 hRe)
          refine ⟨rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart, by simp, ?_, ?_⟩
          · read_chart [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart, centeredResonantLogChart, logConditions, rootTest, aligned, order,
              Int.cast_neg, hr, hc, he, horder] at ⊢
          · have hloc := hcont.neg.eventually (Complex.isOpen_slitPlane.mem_nhds hslit')
            filter_upwards [ht.2, hloc] with u hu hs
            read_chart [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction] at hu
            read_chart [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredResonanceOnNegativeLogChart,
              centeredResonantLogChart, rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction, undefinedOnBranchCutsOf,
              undefinedAtZerosOf, Int.cast_neg, hs, Complex.slitPlane_ne_zero hs] at ⊢
            exact ⟨hu, Or.inr (Or.inl (by change -(env "d" + env "e" * u) ∈ Complex.slitPlane at hs; simpa only [neg_add_rev] using hs))⟩
      · refine ⟨rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReductionAtCenteredNonresonantOrder, cs, rootTest, aligned, order, Int.cast_neg, hr, hc, he, horder] at ⊢
    · refine ⟨rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction, Int.cast_neg, hr, hi, hp, he, hc] at ⊢

end OSR.Rubi
