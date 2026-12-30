module

public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsAtSharedAffineRoots
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules063To092WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.ConstantAffinePower
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Constant first affine powers

These reductions keep the written integrand and pull its stationary first factor outside the residual integral.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- At zero first slope, take its constant power outside the residual integral. -/
def rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAtConstantAffinePower : CalculusRule :=
  { rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction with
    id := "integration.rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAtConstantAffinePower"
    result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))
      (.pow quadraticAPlusBTimesXPlusCTimesXSquared (.int (-1))))]
    conditions := [.eq (.var "e") (.int 0)] }

theorem rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAtConstantAffinePower_holds_real :
    rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAtConstantAffinePower.HoldsForAllExponents .real :=
  InterpretationLaws.real.reduction_holds_pull_constant_affine_power_from_product (by intros; rfl) (by intros; rfl) (by decide)

theorem rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAtConstantAffinePower_holds_complex :
    rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAtConstantAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  InterpretationLaws.complex.reduction_holds_pull_constant_affine_power_from_product (by intros; rfl) (by intros; rfl) (by decide)

/-- At zero first slope, take its constant power outside the residual integral. -/
def rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAtConstantAffinePower : CalculusRule :=
  { rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAtConstantAffinePower"
    shape := .antiderivRec
    result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))
      (.pow quadraticAPlusBTimesXPlusCTimesXSquared (.var "p")))]
    conditions := [.eq (.var "e") (.int 0)] }

theorem rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAtConstantAffinePower_holds_real :
    rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAtConstantAffinePower.HoldsForAllExponents .real :=
  InterpretationLaws.real.reduction_holds_pull_constant_affine_power_from_product (by intros; rfl) (by intros; rfl) (by decide)

theorem rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAtConstantAffinePower_holds_complex :
    rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedFormAtConstantAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  InterpretationLaws.complex.reduction_holds_pull_constant_affine_power_from_product (by intros; rfl) (by intros; rfl) (by decide)

/-- At zero first slope, take its constant power outside the residual integral. -/
def rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower : CalculusRule :=
  { rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower"
    result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))
      (.pow quadraticAPlusBTimesXPlusCTimesXSquared (.var "p")))]
    conditions := [.eq (.var "e") (.int 0)] }

theorem rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower_holds_real :
    rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower.HoldsForAllExponents .real :=
  InterpretationLaws.real.reduction_holds_pull_constant_affine_power_from_product (by intros; rfl) (by intros; rfl) (by decide)

theorem rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower_holds_complex :
    rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  InterpretationLaws.complex.reduction_holds_pull_constant_affine_power_from_product (by intros; rfl) (by intros; rfl) (by decide)

/-- At zero first slope, take its constant power outside the residual integral. -/
def rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower : CalculusRule :=
  { rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower"
    result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))
      (.pow quadraticAPlusBTimesXPlusCTimesXSquared (.var "p")))]
    conditions := [.eq (.var "e") (.int 0)] }

theorem rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower_holds_real :
    rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower.HoldsForAllExponents .real :=
  InterpretationLaws.real.reduction_holds_pull_constant_affine_power_from_product (by intros; rfl) (by intros; rfl) (by decide)

theorem rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower_holds_complex :
    rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  InterpretationLaws.complex.reduction_holds_pull_constant_affine_power_from_product (by intros; rfl) (by intros; rfl) (by decide)

/-- At zero first slope, take its constant power outside the residual integral. -/
def rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower : CalculusRule :=
  { rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower"
    result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))
      (.pow quadraticAPlusBTimesXPlusCTimesXSquared (.var "p")))]
    conditions := [.eq (.var "e") (.int 0)] }

theorem rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower_holds_real :
    rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower.HoldsForAllExponents .real :=
  InterpretationLaws.real.reduction_holds_pull_constant_affine_power_from_product (by intros; rfl) (by intros; rfl) (by decide)

theorem rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower_holds_complex :
    rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  InterpretationLaws.complex.reduction_holds_pull_constant_affine_power_from_product (by intros; rfl) (by intros; rfl) (by decide)

/-- At zero first slope, take its constant power outside the residual integral. -/
def rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower : CalculusRule :=
  { rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower"
    result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))
      (.pow quadraticAPlusBTimesXPlusCTimesXSquared (.var "p")))]
    conditions := [.eq (.var "e") (.int 0)] }

theorem rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower_holds_real :
    rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower.HoldsForAllExponents .real :=
  InterpretationLaws.real.reduction_holds_pull_constant_affine_power_from_product (by intros; rfl) (by intros; rfl) (by decide)

theorem rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower_holds_complex :
    rubi01_02_01_03Rule080TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  InterpretationLaws.complex.reduction_holds_pull_constant_affine_power_from_product (by intros; rfl) (by intros; rfl) (by decide)

/-- At zero first slope, take its constant power outside the residual integral. -/
def rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtConstantAffinePower : CalculusRule :=
  { rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction with
    id := "integration.rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtConstantAffinePower"
    excluded := []
    result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .root
      (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))
      (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))]
    conditions := [.eq (.var "e") (.int 0)] }

theorem rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtConstantAffinePower_holds_real :
    rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtConstantAffinePower.HoldsForAllExponents .real :=
  InterpretationLaws.real.reduction_holds_pull_constant_affine_power_from_product (by intros; rfl) (by intros; rfl) (by decide)

theorem rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtConstantAffinePower_holds_complex :
    rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtConstantAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  InterpretationLaws.complex.reduction_holds_pull_constant_affine_power_from_product (by intros; rfl) (by intros; rfl) (by decide)

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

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


private theorem odd_half_ne_int {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {v : 𝕜} (a : ℤ)
    (ha : ¬ (2 : ℤ) ∣ a) (hv : v * ((2 : ℤ) : 𝕜) = (a : 𝕜)) (k : ℤ) : v ≠ k :=
  fun h => InterpretationLaws.not_exists_int_and_of_not_dvd (𝕜 := 𝕜) (Q := fun _ => True)
    a 2 ha hv ⟨k, h, trivial⟩

/-- Exactly the written fractional-order tests, with no slope restriction. -/
def rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten : CalculusRule :=
  {rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction with
    id := rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction.id ++ "AsWritten"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:94"
    conditions := [.rat (.var "m"),
      .nint (.var "m"),
      .gt (.int (-1)) (.var "m")] }

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten
  let env : String → ℝ := fun s => if s = "m" then -(3 / 2) else if s = "e" ∨ s = "c" then 0 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction, env, FieldInterpretation.real, PowerExtension.real]
    refine ⟨⟨-(3 / 2 : ℚ), by norm_num⟩, fun k hk => ?_⟩
    exact odd_half_ne_int (-3) (by decide) (by norm_num) k ((intValue?_eq_some_iff _ _).1 hk)
  · filter_upwards [affine_chart_real] with v hv
    real_defined [r, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction, env, Function.update, hv, hv.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten
  let env : String → ℂ := fun s => if s = "m" then -(3 / 2) else if s = "e" ∨ s = "c" then 0 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction, env]
    refine ⟨⟨-(3 / 2 : ℚ), by norm_num⟩, odd_half_ne_int (-3) (by decide) (by norm_num)⟩
  · filter_upwards [affine_chart_complex] with v hv
    complex_defined [r, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction, env, hv, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction, env]

/-- The written source divides into constant, shared-root, and nonzero-resultant cases. -/
theorem rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten [] [rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAtConstantAffinePower, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAtSharedRoot, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction] .real := by
  let env : String → ℝ := fun k => if k = "e" ∨ k = "c" then 0 else if k = "m" then -(3 / 2) else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction, env] at ⊢
    refine ⟨⟨-(3 / 2 : ℚ), by norm_num⟩, fun k hk => ?_⟩
    exact odd_half_ne_int (-3) (by decide) (by norm_num) k hk
  · filter_upwards [affine_chart_real] with v hv
    read_chart [rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction, env, hv, hv.ne'] at ⊢
  · intro E _ env t ht
    have hm := ht.1 (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten])
    read_chart [Int.cast_neg] at hm
    have hm₀ : env "m" ≠ 0 := by intro h; linarith
    have hm₁ : env "m" + 1 ≠ 0 := by intro h; linarith
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAtConstantAffinePower, he] at ⊢
    by_cases hr : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0
    · have hr' : env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") + env "a" * env "e" ^ 2 = 0 := by
        linear_combination hr
      refine ⟨rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAtSharedRoot, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAtSharedRoot, he, hm₀, hr'] at ⊢
    · have hr' : env "a" * env "e" ^ 2 + env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") ≠ 0 := by
        intro h
        exact hr (by linear_combination h)
      refine ⟨rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction, hm₁, hr'] at ⊢

/-- The written source divides into constant, shared-root, and nonzero-resultant cases. -/
theorem rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten [] [rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAtConstantAffinePower, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAtSharedRoot, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction] .complex := by
  let env : String → ℂ := fun k => if k = "e" ∨ k = "c" then 0 else if k = "m" then -(3 / 2) else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction, env] at ⊢
    exact ⟨⟨-(3 / 2 : ℚ), by norm_num⟩, odd_half_ne_int (-3) (by decide) (by norm_num)⟩
  · filter_upwards [affine_chart_complex] with v hv
    read_chart [rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten, rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction, env, hv, Complex.slitPlane_ne_zero hv] at ⊢
  · intro E _ env t ht
    have hm := ht.1 (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAsWritten])
    read_chart [Int.cast_neg] at hm
    have hm' : (env "m").re < -1 := by tauto
    have hm₀ : env "m" ≠ 0 := by intro h; norm_num [h] at hm'
    have hm₁ : env "m" + 1 ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp at h'
      linarith
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAtConstantAffinePower, he] at ⊢
    by_cases hr : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0
    · have hr' : env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") + env "a" * env "e" ^ 2 = 0 := by
        linear_combination hr
      refine ⟨rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAtSharedRoot, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReductionAtSharedRoot, he, hm₀, hr'] at ⊢
    · have hr' : env "a" * env "e" ^ 2 + env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") ≠ 0 := by
        intro h
        exact hr (by linear_combination h)
      refine ⟨rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule018LinearPowerTimesLinearOverQuadraticReduction, hm₁, hr'] at ⊢

end OSR.Rubi
