module

public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRecurrencesAtSharedAffineRoots
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ConstantAffinePower
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- At zero slope, take the unchanged constant affine power outside the integral. -/
def rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtConstantAffinePower : CalculusRule :=
  { rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction with
    id := "integration.rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtConstantAffinePower"
    result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
    integrals := [("I1", .pow quadraticAPlusBTimesXPlusCTimesXSquared (.int (-1)))]
    conditions := [.eq (.var "e") (.int 0)] }

theorem rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtConstantAffinePower_holds_real :
    rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtConstantAffinePower.HoldsForAllExponents .real :=
  InterpretationLaws.real.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide)

theorem rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtConstantAffinePower_holds_complex :
    rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtConstantAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  InterpretationLaws.complex.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide)

/-- At zero slope, take the unchanged constant affine power outside the integral. -/
def rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtConstantAffinePower : CalculusRule :=
  { rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction with
    id := "integration.rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtConstantAffinePower"
    result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
    integrals := [("I1", .pow quadraticAPlusBTimesXPlusCTimesXSquared (.int (-1)))]
    conditions := [.eq (.var "e") (.int 0)] }

theorem rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtConstantAffinePower_holds_real :
    rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtConstantAffinePower.HoldsForAllExponents .real :=
  InterpretationLaws.real.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide)

theorem rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtConstantAffinePower_holds_complex :
    rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtConstantAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  InterpretationLaws.complex.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide)

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])


private theorem affine_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))


private theorem affine_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

/-- The release selectors, without coefficient guards from shape matching. -/
def rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten : CalculusRule :=
  { rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction with
    id := "integration.rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten"
    conditions := [.int (.var "m"),
      .gt (.int (-1)) (.var "m")] }

/-- At zero slope the printed reciprocal has a zero denominator on a regular source chart. -/
theorem rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, env] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real] with v hv
    real_defined [r, rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, hv, hv.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- At zero slope the printed reciprocal has a zero denominator on a regular source chart. -/
theorem rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, env] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, env, Complex.cpow_natCast]
  · filter_upwards [affine_complex] with v hv
    complex_defined [r, rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, env, Complex.cpow_natCast, hv, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, env, Complex.cpow_natCast]

/-- The release selectors, without coefficient guards from shape matching. -/
def rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten : CalculusRule :=
  { rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction with
    id := "integration.rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten"
    conditions := [.gt (.int (-1)) (.var "m")] }

/-- At zero slope the printed reciprocal has a zero denominator on a regular source chart. -/
theorem rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, env] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real] with v hv
    real_defined [r, rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, hv, hv.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- At zero slope the printed reciprocal has a zero denominator on a regular source chart. -/
theorem rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, env] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, env, Complex.cpow_natCast]
  · filter_upwards [affine_complex] with v hv
    complex_defined [r, rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, env, Complex.cpow_natCast, hv, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, env, Complex.cpow_natCast]

private theorem affine_chart_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem affine_chart_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, intValue?_eq_some_iff, Function.update] $loc)

/-- The written source divides into constant, shared-root, and nonzero-resultant cases. -/
theorem rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten [] [rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtConstantAffinePower, rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction] .real := by
  let env : String → ℝ := fun k => if k = "e" ∨ k = "c" then 0 else if k = "m" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, env] at ⊢
  · filter_upwards [affine_chart_real] with v hv
    read_chart [rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, env, hv, hv.ne'] at ⊢
  · intro E _ env t ht
    have hm := ht.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    read_chart [Int.cast_neg] at hm
    have hm₀ : env "m" ≠ 0 := by intro h; linarith
    have hm₁ : env "m" + 1 ≠ 0 := by intro h; linarith
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtConstantAffinePower, he] at ⊢
    by_cases hr : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0
    · have hr' : env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") + env "a" * env "e" ^ 2 = 0 := by
        linear_combination hr
      refine ⟨rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot, he, hm₀, hr'] at ⊢
    · have hr' : env "a" * env "e" ^ 2 + env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") ≠ 0 := by
        intro h
        exact hr (by linear_combination h)
      refine ⟨rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, hm₁, hr'] at ⊢

/-- The written source divides into constant, shared-root, and nonzero-resultant cases. -/
theorem rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten [] [rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtConstantAffinePower, rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction] .complex := by
  let env : String → ℂ := fun k => if k = "e" ∨ k = "c" then 0 else if k = "m" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, env] at ⊢
  · filter_upwards [affine_chart_complex] with v hv
    read_chart [rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, env, hv, Complex.slitPlane_ne_zero hv] at ⊢
  · intro E _ env t ht
    have hm := ht.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    read_chart [Int.cast_neg] at hm
    have hm' : (env "m").re < -1 := by tauto
    have hm₀ : env "m" ≠ 0 := by intro h; norm_num [h] at hm'
    have hm₁ : env "m" + 1 ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp at h'
      linarith
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtConstantAffinePower, he] at ⊢
    by_cases hr : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0
    · have hr' : env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") + env "a" * env "e" ^ 2 = 0 := by
        linear_combination hr
      refine ⟨rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot, he, hm₀, hr'] at ⊢
    · have hr' : env "a" * env "e" ^ 2 + env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") ≠ 0 := by
        intro h
        exact hr (by linear_combination h)
      refine ⟨rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, hm₁, hr'] at ⊢

/-- The written source divides into constant, shared-root, and nonzero-resultant cases. -/
theorem rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten [] [rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtConstantAffinePower, rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtSharedRoot, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction] .real := by
  let env : String → ℝ := fun k => if k = "e" ∨ k = "c" then 0 else if k = "m" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, env] at ⊢
  · filter_upwards [affine_chart_real] with v hv
    read_chart [rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, env, hv, hv.ne'] at ⊢
  · intro E _ env t ht
    have hm := ht.1 _ (List.mem_cons_self)
    read_chart [Int.cast_neg] at hm
    have hm₀ : env "m" ≠ 0 := by intro h; linarith
    have hm₁ : env "m" + 1 ≠ 0 := by intro h; linarith
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtConstantAffinePower, he] at ⊢
    by_cases hr : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0
    · have hr' : env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") + env "a" * env "e" ^ 2 = 0 := by
        linear_combination hr
      refine ⟨rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtSharedRoot, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtSharedRoot, he, hm₀, hr'] at ⊢
    · have hr' : env "a" * env "e" ^ 2 + env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") ≠ 0 := by
        intro h
        exact hr (by linear_combination h)
      refine ⟨rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, hm₁, hr'] at ⊢

/-- The written source divides into constant, shared-root, and nonzero-resultant cases. -/
theorem rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten [] [rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtConstantAffinePower, rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtSharedRoot, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction] .complex := by
  let env : String → ℂ := fun k => if k = "e" ∨ k = "c" then 0 else if k = "m" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, env] at ⊢
  · filter_upwards [affine_chart_complex] with v hv
    read_chart [rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAsWritten, rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, env, hv, Complex.slitPlane_ne_zero hv] at ⊢
  · intro E _ env t ht
    have hm := ht.1 _ (List.mem_cons_self)
    read_chart [Int.cast_neg] at hm
    have hm' : (env "m").re < -1 := by tauto
    have hm₀ : env "m" ≠ 0 := by intro h; norm_num [h] at hm'
    have hm₁ : env "m" + 1 ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp at h'
      linarith
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtConstantAffinePower, he] at ⊢
    by_cases hr : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0
    · have hr' : env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") + env "a" * env "e" ^ 2 = 0 := by
        linear_combination hr
      refine ⟨rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtSharedRoot, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtSharedRoot, he, hm₀, hr'] at ⊢
    · have hr' : env "a" * env "e" ^ 2 + env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") ≠ 0 := by
        intro h
        exact hr (by linear_combination h)
      refine ⟨rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, hm₁, hr'] at ⊢

end OSR.Rubi
