module

public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsAtTwoAffineRoots
public import OSR.Toolkit.CenteredQuadraticPrimitive
public import OSR.Toolkit.StationaryAffineProducts
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.ConstantAffinePower
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Both affine factors share the quadratic roots

The first affine root has already been matched. The second may match too,
so the coefficient dividing by its mismatch is not defined. The witnesses
use a regular source neighborhood of `x = 2`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit OSR.Toolkit.CenteredPowerPrimitive Filter Topology

open OSR.Toolkit.StationaryAffineProducts (secondConstant secondSlopeZero pull_second_affine_power)

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, Complex.div_re, Complex.div_im, Complex.normSq_apply, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem odd_half_ne_int {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {v : 𝕜} (a : ℤ)
    (ha : ¬ (2 : ℤ) ∣ a) (hv : v * ((2 : ℤ) : 𝕜) = (a : 𝕜)) (k : ℤ) : v ≠ k :=
  fun h => InterpretationLaws.not_exists_int_and_of_not_dvd (𝕜 := 𝕜) (Q := fun _ => True)
    a 2 ha hv ⟨k, h, trivial⟩

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, List.forall_mem_cons, List.not_mem_nil, intValue?_eq_some_iff, Function.update] $loc)

/-- The written rule under its original selectors. -/
def rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction with
    id := rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction.id ++ "AsWritten"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:24"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .nint (.var "p"),
      .eq (.app2 .add (.var "m") (.var "p")) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .rat (.var "n")] }

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := fun s => if s = "m" then 3 / 2 else if s = "n" then 1
    else if s = "p" then -(3 / 2) else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    exact ⟨odd_half_ne_int (v := (-(3 / 2) : ℝ)) (-3) (by decide) (by norm_num), ⟨1, by norm_num⟩⟩
  · have cu : ContinuousAt (fun v : ℝ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℝ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℝ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v := cu.eventually (lt_mem_nhds (by norm_num))
    have hv : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < 2 + v := cv.eventually (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -2 + v + v ^ 2 := cq.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hu, hv, hq] with v hu hv hq
    real_defined [r, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, env, Function.update, hu, hv, hq, hu.ne', hv.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := fun s => if s = "m" then 3 / 2 else if s = "n" then 1
    else if s = "p" then -(3 / 2) else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, env]
    exact ⟨odd_half_ne_int (v := (-(3 / 2) : ℂ)) (-3) (by decide) (by norm_num), ⟨1, by norm_num⟩⟩
  · have cu : ContinuousAt (fun v : ℂ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℂ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℂ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v) ∈ Complex.slitPlane := cu.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hv : ∀ᶠ v in 𝓝 (2 : ℂ), (2 + v) ∈ Complex.slitPlane := cv.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (2 : ℂ), (-2 + v + v ^ 2) ∈ Complex.slitPlane := cq.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hu, hv, hq] with v hu hv hq
    complex_defined [r, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, env, hu, hv, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hq]
  · intro Φ
    complex_defined [r, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, env]

/-- Extract the stationary first affine power without changing its exponent. -/
def rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantFirstAffinePower : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantFirstAffinePower"
    shape := .antiderivRec
    result := mul (.pow d m) (Expr.var "I1")
    integrals := [("I1", .app2 .mul (.pow (add (Expr.var "f") (mul (Expr.var "g") x)) (Expr.var "n")) (.pow quad p))]
    conditions := [.eq e (z 0)] }

/-- Extract the stationary second affine power without changing its exponent. -/
def rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower"
    shape := .antiderivRec
    result := mul secondConstant (Expr.var "I1")
    integrals := [("I1", mul (.pow affine m) (.pow quad p))]
    conditions := [secondSlopeZero] }

theorem rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantFirstAffinePower_holds_real :
    rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantFirstAffinePower.HoldsForAllExponents .real := .of_off_all_cuts_real (InterpretationLaws.real.reduction_holds_pull_constant_affine_power_from_product (by intros; rfl) (by intros; rfl) (by decide))

theorem rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower_holds_real :
    rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower.HoldsForAllExponents .real := .of_off_all_cuts_real (pull_second_affine_power InterpretationLaws.real)

/-- The two stationary charts and the two moving charts cover the literal list selectors. -/
theorem rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantFirstAffinePower, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction] .real := by
  let env : String → ℝ := fun s => if s = "m" then 3 / 2 else if s = "n" then 1
    else if s = "p" then -(3 / 2) else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    exact ⟨odd_half_ne_int (v := (-(3 / 2) : ℝ)) (-3) (by decide) (by norm_num), ⟨1, by norm_num⟩⟩
  · simp only [CoverageReading.real]
    have cu : ContinuousAt (fun v : ℝ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℝ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℝ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v := cu.eventually (lt_mem_nhds (by norm_num))
    have hv : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < 2 + v := cv.eventually (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -2 + v + v ^ 2 := cq.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hu, hv, hq] with v hu hv hq
    real_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, env, Function.update, hu, hv, hq, hu.ne', hv.ne', hq.ne']
  · intro EI _ env t ht
    have hw := ht.1
    read_chart [rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten, Int.cast_neg] at hw
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantFirstAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantFirstAffinePower, he] at ⊢
    by_cases hg : env "g" = 0
    · refine ⟨rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower, secondSlopeZero, hg] at ⊢
    obtain ⟨_, _, hr, hp, hs, hx⟩ := hw
    by_cases hd : env "b" * env "e" * env "g" + -(env "c" * env "d" * env "g") + -(env "c" * env "e" * env "f") = 0
    · refine ⟨rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots, Int.cast_neg, hr, hs, hx, he, hg, hd] at ⊢
    · have hz : env "p" + 1 ≠ 0 := by
        intro h
        have hu : env "p" = -1 := by linear_combination h
        have hlt := hx.1
        simp [hu] at hlt
      refine ⟨rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, Int.cast_neg, hr, hs, hx, he, hg, hd, hz] at ⊢

theorem rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantFirstAffinePower_holds_complex :
    rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantFirstAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (InterpretationLaws.complex.reduction_holds_pull_constant_affine_power_from_product (by intros; rfl) (by intros; rfl) (by decide))

theorem rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower_holds_complex :
    rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (pull_second_affine_power InterpretationLaws.complex)

/-- The two stationary charts and the two moving charts cover the literal list selectors. -/
theorem rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantFirstAffinePower, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction] .complex := by
  let env : String → ℂ := fun s => if s = "m" then 3 / 2 else if s = "n" then 1
    else if s = "p" then -(3 / 2) else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.complex]
    complex_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, env]
    exact ⟨odd_half_ne_int (v := (-(3 / 2) : ℂ)) (-3) (by decide) (by norm_num), ⟨1, by norm_num⟩⟩
  · simp only [CoverageReading.complex]
    have cu : ContinuousAt (fun v : ℂ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℂ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℂ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v) ∈ Complex.slitPlane := cu.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hv : ∀ᶠ v in 𝓝 (2 : ℂ), (2 + v) ∈ Complex.slitPlane := cv.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (2 : ℂ), (-2 + v + v ^ 2) ∈ Complex.slitPlane := cq.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hu, hv, hq] with v hu hv hq
    complex_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, env, hu, hv, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hq]
  · intro EI _ env t ht
    have hw := ht.1
    read_chart [rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsWritten, Int.cast_neg] at hw
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantFirstAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantFirstAffinePower, he] at ⊢
    by_cases hg : env "g" = 0
    · refine ⟨rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower, secondSlopeZero, hg] at ⊢
    obtain ⟨_, _, hr, hp, hs, hx⟩ := hw
    by_cases hd : env "b" * env "e" * env "g" + -(env "c" * env "d" * env "g") + -(env "c" * env "e" * env "f") = 0
    · refine ⟨rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots, Int.cast_neg, hr, hs, hx, he, hg, hd] at ⊢
    · have hz : env "p" + 1 ≠ 0 := by
        intro h
        have hu : env "p" = -1 := by linear_combination h
        have hlt := hx.1
        simp [hu] at hlt
      refine ⟨rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, Int.cast_neg, hr, hs, hx, he, hg, hd, hz] at ⊢

/-- The written rule under its original selectors. -/
def rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction with
    id := rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction.id ++ "AsWritten"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:25"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .nint (.var "p"),
      .eq (.app2 .add (.var "m") (.var "p")) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .rat (.var "n")] }

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten
  let env : String → ℝ := fun s => if s = "m" then 3 / 2 else if s = "n" then 1
    else if s = "p" then -(3 / 2) else if s = "a" then -1 else if s = "d" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    exact ⟨odd_half_ne_int (v := (-(3 / 2) : ℝ)) (-3) (by decide) (by norm_num), ⟨1, by norm_num⟩⟩
  · have cu : ContinuousAt (fun v : ℝ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℝ => 1 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℝ => -1 + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v := cu.eventually (lt_mem_nhds (by norm_num))
    have hv : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < 1 + v := cv.eventually (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v ^ 2 := cq.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hu, hv, hq] with v hu hv hq
    real_defined [r, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, Function.update, hu, hv, hq, hu.ne', hv.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten
  let env : String → ℂ := fun s => if s = "m" then 3 / 2 else if s = "n" then 1
    else if s = "p" then -(3 / 2) else if s = "a" then -1 else if s = "d" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, env]
    exact ⟨odd_half_ne_int (v := (-(3 / 2) : ℂ)) (-3) (by decide) (by norm_num), ⟨1, by norm_num⟩⟩
  · have cu : ContinuousAt (fun v : ℂ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℂ => 1 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℂ => -1 + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v) ∈ Complex.slitPlane := cu.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hv : ∀ᶠ v in 𝓝 (2 : ℂ), (1 + v) ∈ Complex.slitPlane := cv.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v ^ 2) ∈ Complex.slitPlane := cq.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hu, hv, hq] with v hu hv hq
    complex_defined [r, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, hu, hv, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hq]
  · intro Φ
    complex_defined [r, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, env]

/-- Extract the stationary first affine power without changing its exponent. -/
def rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantFirstAffinePower : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantFirstAffinePower"
    shape := .antiderivRec
    result := mul (.pow d m) (Expr.var "I1")
    integrals := [("I1", .app2 .mul (.pow (add (Expr.var "f") (mul (Expr.var "g") x)) (Expr.var "n")) (.pow (add a (mul c (.pow x (z 2)))) p))]
    conditions := [.eq e (z 0)] }

/-- Extract the stationary second affine power without changing its exponent. -/
def rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantSecondAffinePower : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantSecondAffinePower"
    shape := .antiderivRec
    result := mul secondConstant (Expr.var "I1")
    integrals := [("I1", mul (.pow affine m) (.pow (add a (mul c (.pow x (z 2)))) p))]
    conditions := [secondSlopeZero] }

theorem rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantFirstAffinePower_holds_real :
    rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantFirstAffinePower.HoldsForAllExponents .real := .of_off_all_cuts_real (InterpretationLaws.real.reduction_holds_pull_constant_affine_power_from_product (by intros; rfl) (by intros; rfl) (by decide))

theorem rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantSecondAffinePower_holds_real :
    rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantSecondAffinePower.HoldsForAllExponents .real := .of_off_all_cuts_real (pull_second_affine_power InterpretationLaws.real)

/-- The two stationary charts and the two moving charts cover the literal list selectors. -/
theorem rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten [] [rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantFirstAffinePower, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantSecondAffinePower, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction] .real := by
  let env : String → ℝ := fun s => if s = "m" then 3 / 2 else if s = "n" then 1
    else if s = "p" then -(3 / 2) else if s = "a" then -1 else if s = "d" then -1 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    exact ⟨odd_half_ne_int (v := (-(3 / 2) : ℝ)) (-3) (by decide) (by norm_num), ⟨1, by norm_num⟩⟩
  · simp only [CoverageReading.real]
    have cu : ContinuousAt (fun v : ℝ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℝ => 1 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℝ => -1 + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v := cu.eventually (lt_mem_nhds (by norm_num))
    have hv : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < 1 + v := cv.eventually (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v ^ 2 := cq.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hu, hv, hq] with v hu hv hq
    real_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, Function.update, hu, hv, hq, hu.ne', hv.ne', hq.ne']
  · intro EI _ env t ht
    have hw := ht.1
    read_chart [rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten, Int.cast_neg] at hw
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantFirstAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantFirstAffinePower, he] at ⊢
    by_cases hg : env "g" = 0
    · refine ⟨rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantSecondAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantSecondAffinePower, secondSlopeZero, hg] at ⊢
    obtain ⟨_, hr, hp, hs, hx⟩ := hw
    by_cases hd : env "d" * env "g" + env "e" * env "f" = 0
    · refine ⟨rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots, Int.cast_neg, hr, hs, hx, he, hg, hd] at ⊢
    · have hz : env "p" + 1 ≠ 0 := by
        intro h
        have hu : env "p" = -1 := by linear_combination h
        have hlt := hx.1
        simp [hu] at hlt
      refine ⟨rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, Int.cast_neg, hr, hs, hx, he, hg, hd, hz] at ⊢

theorem rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantFirstAffinePower_holds_complex :
    rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantFirstAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (InterpretationLaws.complex.reduction_holds_pull_constant_affine_power_from_product (by intros; rfl) (by intros; rfl) (by decide))

theorem rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantSecondAffinePower_holds_complex :
    rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantSecondAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (pull_second_affine_power InterpretationLaws.complex)

/-- The two stationary charts and the two moving charts cover the literal list selectors. -/
theorem rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten [] [rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantFirstAffinePower, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantSecondAffinePower, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction] .complex := by
  let env : String → ℂ := fun s => if s = "m" then 3 / 2 else if s = "n" then 1
    else if s = "p" then -(3 / 2) else if s = "a" then -1 else if s = "d" then -1 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.complex]
    complex_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, env]
    exact ⟨odd_half_ne_int (v := (-(3 / 2) : ℂ)) (-3) (by decide) (by norm_num), ⟨1, by norm_num⟩⟩
  · simp only [CoverageReading.complex]
    have cu : ContinuousAt (fun v : ℂ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℂ => 1 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℂ => -1 + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v) ∈ Complex.slitPlane := cu.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hv : ∀ᶠ v in 𝓝 (2 : ℂ), (1 + v) ∈ Complex.slitPlane := cv.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v ^ 2) ∈ Complex.slitPlane := cq.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hu, hv, hq] with v hu hv hq
    complex_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, hu, hv, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hq]
  · intro EI _ env t ht
    have hw := ht.1
    read_chart [rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsWritten, Int.cast_neg] at hw
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantFirstAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantFirstAffinePower, he] at ⊢
    by_cases hg : env "g" = 0
    · refine ⟨rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantSecondAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtConstantSecondAffinePower, secondSlopeZero, hg] at ⊢
    obtain ⟨_, hr, hp, hs, hx⟩ := hw
    by_cases hd : env "d" * env "g" + env "e" * env "f" = 0
    · refine ⟨rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots, Int.cast_neg, hr, hs, hx, he, hg, hd] at ⊢
    · have hz : env "p" + 1 ≠ 0 := by
        intro h
        have hu : env "p" = -1 := by linear_combination h
        have hlt := hx.1
        simp [hu] at hlt
      refine ⟨rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, Int.cast_neg, hr, hs, hx, he, hg, hd, hz] at ⊢

end OSR.Rubi
