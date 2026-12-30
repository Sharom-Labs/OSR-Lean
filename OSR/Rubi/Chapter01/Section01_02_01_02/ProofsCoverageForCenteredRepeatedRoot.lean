module

public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsAtRepeatedQuadraticRootByPrimitive
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.ConstantAffinePower
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Coverage of the centered affine–quadratic recurrence

The centered relation forces zero affine slope if the quadratic drops to
degree one. The remaining cases split by degree and discriminant.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit
  OSR.Toolkit.RepeatedRootPrimitive Filter Topology

private theorem sample_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + 2 * v + v ^ 2 := by
  have h : ContinuousAt (fun v : ℝ => 1 + 2 * v + v ^ 2) 0 := by fun_prop
  exact h.eventually (lt_mem_nhds (by norm_num))

private theorem sample_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 0 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, one_div, complex_sqrt_eq_zero, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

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

/-- The linear-degree chart has a stationary affine factor. -/
def rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower : CalculusRule :=
  { rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower"
    result := mul (.pow (v "d") (v "m")) (v "I1")
    integrals := [("I1", .pow q (v "p"))]
    conditions := [.eq (v "e") (z 0)] }

theorem rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower_holds_real :
    rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower.HoldsForAllExponents .real :=
  InterpretationLaws.real.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide)

theorem rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower_holds_complex :
    rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  InterpretationLaws.complex.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide)

/-- The original selectors, which do not impose a nonzero implicit degree. -/
def rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  { rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction.id ++ "AsWritten"
    conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
      .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .ge (.int 1) (.var "m"),
      .rat (.var "m"),
      .int (.app2 .mul (.int 2) (.var "p"))] }

/-- The repeated root makes the written result undefined over `ℝ`. -/
theorem rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -3 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · filter_upwards [sample_real, scale_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, List.head!]

/-- The repeated root makes the written result undefined over `ℂ`. -/
theorem rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -3 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, env]
    exact ⟨1, by norm_num⟩
  · filter_upwards [sample_complex, scale_complex] with v hv hl
    have hn := Complex.slitPlane_ne_zero hv
    have hln := Complex.slitPlane_ne_zero hl
    complex_defined [r, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, env, hv, hl, hn, hln]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, env]

/-- The repeated-root and constant charts fill the discriminant gap. -/
theorem rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction] .real := by
  let env : String → ℝ := fun k => if k = "b" then 2 else if k = "m" then 0 else if k = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, env] at ⊢
    exact ⟨0, by norm_num⟩
  · filter_upwards [sample_real, scale_real] with u hv hl
    read_chart [rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, env, hv, hl, hv.ne', hl.ne'] at ⊢
  · intro E _ env t ht
    let centered := add (mul (mul (z 2) (v "c")) (v "d")) (mul (mul (z (-1)) (v "b")) (v "e"))
    have hcenter := ht.1 (.eq centered (z 0)) (by simp [rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten, centered])
    have hpraw := ht.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten])
    read_chart [Int.cast_neg, centered] at hcenter hpraw
    have hp : env "p" < -1 := hpraw
    have hp1 : env "p" + 1 ≠ 0 := by intro h; linarith
    have h2p : 2 * env "p" + 1 ≠ 0 := by intro h; linarith
    by_cases hc : env "c" = 0
    · by_cases hb : env "b" = 0
      · refine ⟨rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic, hb, hc] at ⊢
      · have he : env "e" = 0 := by
          have hbe : env "b" * env "e" = 0 := by simpa [hc, neg_mul, ← mul_assoc] using hcenter
          exact (mul_eq_zero.mp hbe).resolve_left hb
        refine ⟨rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, he] at ⊢
    · by_cases hΔ : env "b" ^ 2 = 4 * env "a" * env "c"
      · have hdisc : env "b" ^ 2 + -(4 * env "a" * env "c") = 0 := by linear_combination hΔ
        refine ⟨rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot, hdisc, hc, h2p] at ⊢
      · have hdisc : env "b" ^ 2 + -(4 * env "a" * env "c") ≠ 0 := by
          intro h
          exact hΔ (by linear_combination h)
        refine ⟨rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, hcenter, hdisc, hc, hp1] at ⊢

/-- The repeated-root and constant charts fill the discriminant gap. -/
theorem rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction] .complex := by
  let env : String → ℂ := fun k => if k = "b" then 2 else if k = "m" then 0 else if k = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, env] at ⊢
    exact ⟨0, by norm_num⟩
  · filter_upwards [sample_complex, scale_complex] with u hv hl
    read_chart [rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl] at ⊢
  · intro E _ env t ht
    let centered := add (mul (mul (z 2) (v "c")) (v "d")) (mul (mul (z (-1)) (v "b")) (v "e"))
    have hcenter := ht.1 (.eq centered (z 0)) (by simp [rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten, centered])
    have hpraw := ht.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsWritten])
    read_chart [Int.cast_neg, centered] at hcenter hpraw
    have hp : (env "p").re < -1 := hpraw.2
    have hp1 : env "p" + 1 ≠ 0 := by
      intro h
      have hr := congrArg Complex.re h
      norm_num at hr
      linarith
    have h2p : 2 * env "p" + 1 ≠ 0 := by
      intro h
      have hr := congrArg Complex.re h
      norm_num [Complex.mul_re] at hr
      linarith
    by_cases hc : env "c" = 0
    · by_cases hb : env "b" = 0
      · refine ⟨rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic, hb, hc] at ⊢
      · have he : env "e" = 0 := by
          have hbe : env "b" * env "e" = 0 := by simpa [hc, neg_mul, ← mul_assoc] using hcenter
          exact (mul_eq_zero.mp hbe).resolve_left hb
        refine ⟨rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower, he] at ⊢
    · by_cases hΔ : env "b" ^ 2 = 4 * env "a" * env "c"
      · have hdisc : env "b" ^ 2 + -(4 * env "a" * env "c") = 0 := by linear_combination hΔ
        refine ⟨rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot, hdisc, hc, h2p] at ⊢
      · have hdisc : env "b" ^ 2 + -(4 * env "a" * env "c") ≠ 0 := by
          intro h
          exact hΔ (by linear_combination h)
        refine ⟨rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, hcenter, hdisc, hc, hp1] at ⊢

end OSR.Rubi
