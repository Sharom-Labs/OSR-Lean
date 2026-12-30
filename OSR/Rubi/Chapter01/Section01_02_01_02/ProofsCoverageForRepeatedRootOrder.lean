module

public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsAtRepeatedQuadraticRootByPrimitive
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Literal coverage of the resonant affine–quadratic reductions

Split by the discriminant, then distinguish a nonconstant quadratic with a
repeated root from a constant. Neither nonzero slope nor degree two is a
written selector for these two rules.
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

/-- The printed formula with exactly the two release selectors. -/
def rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  { rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction.id ++ "AsWritten"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
      .gt (.int (-1)) (.var "p")] }

/-- The repeated root makes the written result undefined over `ℝ`. -/
theorem rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "m" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, scale_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, List.head!]

/-- The repeated root makes the written result undefined over `ℂ`. -/
theorem rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "m" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, scale_complex] with v hv hl
    have hn := Complex.slitPlane_ne_zero hv
    have hln := Complex.slitPlane_ne_zero hl
    complex_defined [r, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, env, hv, hl, hn, hln]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, env]

/-- The repeated-root and constant charts fill the discriminant gap. -/
theorem rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction] .real := by
  let env : String → ℝ := fun k => if k = "b" then 2 else if k = "m" then 2 else if k = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, env] at ⊢
  · filter_upwards [sample_real, scale_real] with u hv hl
    read_chart [rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, env, hv, hl, hv.ne', hl.ne'] at ⊢
  · intro E _ env t ht
    have horder := ht.1 (.eq (add (add (v "m") (mul (z 2) (v "p"))) (z 2)) (z 0))
      (by simp [rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hpraw := ht.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten])
    read_chart [Int.cast_neg] at horder hpraw
    have hp : env "p" < -1 := hpraw
    have h2p : 2 * env "p" + 1 ≠ 0 := by intro h; linarith
    have hm : env "m" ≠ 0 := by intro h; linarith
    by_cases hΔ : env "b" ^ 2 = 4 * env "a" * env "c"
    · by_cases hc : env "c" = 0
      · have hb : env "b" = 0 := by simpa [hc, pow_eq_zero_iff] using hΔ
        refine ⟨rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic, hb, hc] at ⊢
      · have hdisc : env "b" ^ 2 + -(4 * env "a" * env "c") = 0 := by linear_combination hΔ
        refine ⟨rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot, hdisc, hc, h2p] at ⊢
    · have hdisc : -(env "b" ^ 2) + 4 * env "a" * env "c" ≠ 0 := by
        intro h
        exact hΔ (by linear_combination -h)
      refine ⟨rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, horder, hdisc, hm] at ⊢

/-- The repeated-root and constant charts fill the discriminant gap. -/
theorem rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction] .complex := by
  let env : String → ℂ := fun k => if k = "b" then 2 else if k = "m" then 2 else if k = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, env] at ⊢
  · filter_upwards [sample_complex, scale_complex] with u hv hl
    read_chart [rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl] at ⊢
  · intro E _ env t ht
    have horder := ht.1 (.eq (add (add (v "m") (mul (z 2) (v "p"))) (z 2)) (z 0))
      (by simp [rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hpraw := ht.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsWritten])
    read_chart [Int.cast_neg] at horder hpraw
    have hp : (env "p").re < -1 := hpraw.2
    have h2p : 2 * env "p" + 1 ≠ 0 := by
      intro h
      have hr := congrArg Complex.re h
      norm_num [Complex.mul_re] at hr
      linarith
    have hm : env "m" ≠ 0 := by
      intro h
      have hr := congrArg Complex.re horder
      norm_num [h, Complex.mul_re] at hr
      linarith
    by_cases hΔ : env "b" ^ 2 = 4 * env "a" * env "c"
    · by_cases hc : env "c" = 0
      · have hb : env "b" = 0 := by simpa [hc, pow_eq_zero_iff] using hΔ
        refine ⟨rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic, hb, hc] at ⊢
      · have hdisc : env "b" ^ 2 + -(4 * env "a" * env "c") = 0 := by linear_combination hΔ
        refine ⟨rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot, hdisc, hc, h2p] at ⊢
    · have hdisc : -(env "b" ^ 2) + 4 * env "a" * env "c" ≠ 0 := by
        intro h
        exact hΔ (by linear_combination -h)
      refine ⟨rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, horder, hdisc, hm] at ⊢

/-- The printed formula with exactly the two release selectors. -/
def rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  { rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction.id ++ "AsWritten"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
      .gt (.int (-1)) (.var "p")] }

/-- The repeated root makes the written result undefined over `ℝ`. -/
theorem rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, scale_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, List.head!]

/-- The repeated root makes the written result undefined over `ℂ`. -/
theorem rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, scale_complex] with v hv hl
    have hn := Complex.slitPlane_ne_zero hv
    have hln := Complex.slitPlane_ne_zero hl
    complex_defined [r, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, env, hv, hl, hn, hln]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, env]

/-- The repeated-root and constant charts fill the discriminant gap. -/
theorem rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction] .real := by
  let env : String → ℝ := fun k => if k = "b" then 2 else if k = "m" then 1 else if k = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, env] at ⊢
  · filter_upwards [sample_real, scale_real] with u hv hl
    read_chart [rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, env, hv, hl, hv.ne', hl.ne'] at ⊢
  · intro E _ env t ht
    have horder := ht.1 (.eq (add (add (v "m") (mul (z 2) (v "p"))) (z 3)) (z 0))
      (by simp [rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hpraw := ht.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten])
    read_chart [Int.cast_neg] at horder hpraw
    have hp : env "p" < -1 := hpraw
    have hp1 : env "p" + 1 ≠ 0 := by intro h; linarith
    have h2p : 2 * env "p" + 1 ≠ 0 := by intro h; linarith
    by_cases hΔ : env "b" ^ 2 = 4 * env "a" * env "c"
    · by_cases hc : env "c" = 0
      · have hb : env "b" = 0 := by simpa [hc, pow_eq_zero_iff] using hΔ
        refine ⟨rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic, hb, hc] at ⊢
      · have hdisc : env "b" ^ 2 + -(4 * env "a" * env "c") = 0 := by linear_combination hΔ
        refine ⟨rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot, hdisc, hc, h2p] at ⊢
    · have hdisc : -(env "b" ^ 2) + 4 * env "a" * env "c" ≠ 0 := by
        intro h
        exact hΔ (by linear_combination -h)
      refine ⟨rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, horder, hdisc, hp1] at ⊢

/-- The repeated-root and constant charts fill the discriminant gap. -/
theorem rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction] .complex := by
  let env : String → ℂ := fun k => if k = "b" then 2 else if k = "m" then 1 else if k = "p" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, env] at ⊢
  · filter_upwards [sample_complex, scale_complex] with u hv hl
    read_chart [rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl] at ⊢
  · intro E _ env t ht
    have horder := ht.1 (.eq (add (add (v "m") (mul (z 2) (v "p"))) (z 3)) (z 0))
      (by simp [rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten])
    have hpraw := ht.1 (.gt (z (-1)) (v "p")) (by simp [rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsWritten])
    read_chart [Int.cast_neg] at horder hpraw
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
    by_cases hΔ : env "b" ^ 2 = 4 * env "a" * env "c"
    · by_cases hc : env "c" = 0
      · have hb : env "b" = 0 := by simpa [hc, pow_eq_zero_iff] using hΔ
        refine ⟨rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtConstantQuadratic, hb, hc] at ⊢
      · have hdisc : env "b" ^ 2 + -(4 * env "a" * env "c") = 0 := by linear_combination hΔ
        refine ⟨rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAtRepeatedQuadraticRoot, hdisc, hc, h2p] at ⊢
    · have hdisc : -(env "b" ^ 2) + 4 * env "a" * env "c" ≠ 0 := by
        intro h
        exact hΔ (by linear_combination -h)
      refine ⟨rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, horder, hdisc, hp1] at ⊢

end OSR.Rubi
