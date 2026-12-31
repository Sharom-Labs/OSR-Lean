module

public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRule094
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules012To113
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules038To065OfQuadraticBinomialPower
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules091To116WithPowersOfLinear
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.WeightedDegreeReductions
import OSR.Toolkit.ComplexSquareRoots

@[expose] public section

/-!
# Coincident affine factors in the written reductions

The source is regular near `0` even when the two affine factors coincide.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem sqrt_four_real : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)

private theorem complex_sqrt_sixteen : OSR.ComplexFunctions.sqrt (16 : ℂ) = 4 := by
  have h : Real.sqrt 16 = 4 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  simpa [h] using OSR.Toolkit.complex_sqrt_ofReal (r := 16) (by norm_num)

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem principal_sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : ComplexFunctions.sqrt z ≠ 0 := by
  simp [ComplexFunctions.sqrt, Complex.cpow_eq_zero_iff, hz]

private theorem base_0_real : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + v :=
  (show ContinuousAt (fun v : ℝ => 1 + v) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_0_complex : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + v ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + v) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

private theorem base_1_real : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + -v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => 1 + -v ^ 2) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_1_complex : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + -v ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + -v ^ 2) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

/-- The written expression under its original selectors. -/
def rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm with
    id := rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:40"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
      .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g"))) (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "c" then -1 else if s = "m" then -5 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · real_defined [r, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [base_0_real, base_1_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · real_defined [r, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "c" then -1 else if s = "m" then -5 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · complex_defined [r, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env, intValue?_eq_some_iff]
  · filter_upwards [base_0_complex, base_1_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · complex_defined [r, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env, intValue?_eq_some_iff]

/-- The written expression under its original selectors. -/
def rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction with
    id := rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:135"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .int (.var "n"),
      .gt (.int 0) (.var "n"),
      .int (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))),
      .gt (.int 0) (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))),
      .or (.nint (.var "n")) (.ge (.int 0) (.var "n")),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0)] }

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "c" then -1 else if s = "n" then -2 else if s = "p" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [base_0_real, base_1_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "c" then -1 else if s = "n" then -2 else if s = "p" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction, env, intValue?_eq_some_iff]
  · filter_upwards [base_0_complex, base_1_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction, env, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction, env, intValue?_eq_some_iff]

private theorem base_2_real : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => 1 + v ^ 2) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_2_complex : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + v ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + v ^ 2) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

/-- The written expression under its original selectors. -/
def rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction with
    id := rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.id ++ "AsPrinted"
    excluded := []
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:161"
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
      .gt (.int (-1)) (.var "m"),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "g") (.int 0)] }

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [base_0_real, base_2_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, env, intValue?_eq_some_iff]
  · filter_upwards [base_0_complex, base_2_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, env, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, env, intValue?_eq_some_iff]

/-- The written expression under its original selectors. -/
def rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction with
    id := rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:170"
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
      .ge (.int (-2)) (.var "m"),
      .ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [base_0_real, base_2_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, env, intValue?_eq_some_iff]
  · filter_upwards [base_0_complex, base_2_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, env, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, env, intValue?_eq_some_iff]

/-- The written expression under its original selectors. -/
def rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:94"
    conditions := [.int (.var "p"),
      .gt (.var "p") (.int 0),
      .int (.app2 .mul (.int 2) (.var "m")),
      .gt (.int (-2)) (.app2 .mul (.int 2) (.var "m")),
      .nint (.var "n"),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }

noncomputable def rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.heads : List HeadSemantics := rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" then (1 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_ (h.2 E hE)
  · intro i hi
    simp [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff]
    intro z hz
    have hodd : (2 * z : ℤ) = 1 := by
      exact_mod_cast (show (2 : ℝ) * (z : ℝ) = 1 by linear_combination -2 * hz)
    omega
  · filter_upwards [base_0_real, base_2_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff]

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then (1 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
    (by simpa only [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction, undefinedOnBranchCutsOf, undefinedAtZerosOf]
      using (h.2 E hE).2.2)
  · intro i hi
    simp [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
    intro z hz
    have hodd : (2 * z : ℤ) = 1 := by
      exact_mod_cast (show (2 : ℂ) * (z : ℂ) = 1 by linear_combination -2 * hz)
    omega
  · filter_upwards [base_0_complex, base_2_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff]

/-- The original selectors, without the added result-cut restrictions on the source. -/
def rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm with
    id := rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:162"
    offCutComplex := []
    conditions := [.ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }

noncomputable def rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrinted.heads : List HeadSemantics := rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm.heads

/-- The written closed form has no value at a regular source point. -/
theorem rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrinted.heads .complex := by


  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "a" then -1 else if s = "d" then -1 else if s = "f" then -1 else 1
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have hz : ¬ r.HoldsOnDomain I P (HasValueOffCuts I P .complex r.varyingVariables) (ConditionHoldsWithPrincipalValues I P .complex) r.body := by
    refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 2 ?_ ?_ ?_
    · complex_defined [r, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrinted, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm, env, I, P, DefinedWithPowers, ConditionHoldsWithPowers, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    · have hL : ∀ᶠ v in 𝓝 (2 : ℂ), -1 + v ∈ Complex.slitPlane :=
        (show ContinuousAt (fun v : ℂ => -1 + v) 2 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
      have hQ : ∀ᶠ v in 𝓝 (2 : ℂ), -1 + v ^ 2 ∈ Complex.slitPlane :=
        (show ContinuousAt (fun v : ℂ => -1 + v ^ 2) 2 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
      filter_upwards [hL, hQ] with v hL hQ
      complex_defined [r, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrinted, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm, env, I, P, DefinedWithPowers, ConditionHoldsWithPowers, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, intValue?_eq_some_iff, hL, hQ, complex_sqrt_eq_zero, Complex.slitPlane_ne_zero hL, Complex.slitPlane_ne_zero hQ]
    · complex_defined [r, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrinted, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm, env, I, P, DefinedWithPowers, ConditionHoldsWithPowers, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, List.head!, List.lookup, substitutedValueAtWithPowers, complex_sqrt_four, sqrt_four_real, complex_sqrt_eq_zero, complex_sqrt_sixteen]
  exact hz (by simpa only [r, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrinted, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm, undefinedOnBranchCutsOf, undefinedAtZerosOf] using (h.2 E hE).2.2)

open OSR.Toolkit.BinomialOrderSplitting

/-- The displayed result with the release selectors, without inferred pattern nonzero tests. -/
def rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors : CalculusRule :=
  { rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted with
    id := rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted.id ++ "OnWrittenSelectors"
    conditions := rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted.conditions.take 2 }

/-- The source is defined near zero under the release tests, but the written result divides by zero. -/
theorem rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "c" then -1 else if s = "m" then -5 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · real_defined [r, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [base_0_real, base_1_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · real_defined [r, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The regular complex source at zero still gives a zero divisor in the written result. -/
theorem rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors_not_holds_complex :
    ¬ rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "c" then -1 else if s = "m" then -5 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · complex_defined [r, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env, intValue?_eq_some_iff]
  · filter_upwards [base_0_complex, base_1_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · complex_defined [r, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env, intValue?_eq_some_iff]

/-- Lower one order instead of dividing by the affine determinant. -/
def rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors with shape := .antiderivRec} (.left (.left .factor (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) "d" "e" (.var "x") (.var "m")

def rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

def rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors.heads : List HeadSemantics := []

/-- The determinant-free reduction covers the full written source. -/
theorem rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors.heads [rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  let r := rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors
  let E : HeadInterpretation ℝ := .none
  let env : String → ℝ := fun s => if s = "c" then -1 else if s = "m" then -5 else 1
  refine ⟨by simp, ?_, ⟨E, env, 0, ?_, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp [HeadInterpretation.Admits, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors.heads]
  · simp only [CoverageReading.real]
    real_defined [r, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, E]
  · simp only [CoverageReading.real]
    filter_upwards [base_0_real, base_1_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, E, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

theorem rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectorsByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The determinant-free reduction covers the full written source. -/
theorem rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors.heads [rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectorsByBinomialOrderSplitting] .complex := by
  let r := rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors
  let E : HeadInterpretation ℂ := .none
  let env : String → ℂ := fun s => if s = "c" then -1 else if s = "m" then -5 else 1
  refine ⟨by simp, ?_, ⟨E, env, 0, ?_, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp [HeadInterpretation.Admits, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors.heads]
  · simp only [CoverageReading.complex]
    complex_defined [r, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env, intValue?_eq_some_iff, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, E]
  · simp only [CoverageReading.complex]
    filter_upwards [base_0_complex, base_1_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- The displayed result with the release selectors, without inferred pattern nonzero tests. -/
def rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors : CalculusRule :=
  { rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted with
    id := rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted.id ++ "OnWrittenSelectors"
    conditions := rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted.conditions.take 6 }

/-- The source is defined near zero under the release tests, but the written result divides by zero. -/
theorem rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "c" then -1 else if s = "n" then -2 else if s = "p" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [base_0_real, base_1_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The regular complex source at zero still gives a zero divisor in the written result. -/
theorem rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors_not_holds_complex :
    ¬ rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "c" then -1 else if s = "n" then -2 else if s = "p" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction, env, intValue?_eq_some_iff]
  · filter_upwards [base_0_complex, base_1_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction, env, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction, env, intValue?_eq_some_iff]

/-- Lower one order instead of dividing by the affine determinant. -/
def rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors (.left (.left .factor (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))) "f" "g" (.var "x") (.var "n")

def rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

def rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors.heads : List HeadSemantics := []

/-- The determinant-free reduction covers the full written source. -/
theorem rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors.heads [rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  let r := rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors
  let E : HeadInterpretation ℝ := .none
  let env : String → ℝ := fun s => if s = "c" then -1 else if s = "n" then -2 else if s = "p" then -1 else 1
  refine ⟨by simp, ?_, ⟨E, env, 0, ?_, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp [HeadInterpretation.Admits, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors.heads]
  · simp only [CoverageReading.real]
    real_defined [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, E]
  · simp only [CoverageReading.real]
    filter_upwards [base_0_real, base_1_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, E, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

theorem rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The determinant-free reduction covers the full written source. -/
theorem rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors.heads [rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting] .complex := by
  let r := rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors
  let E : HeadInterpretation ℂ := .none
  let env : String → ℂ := fun s => if s = "c" then -1 else if s = "n" then -2 else if s = "p" then -1 else 1
  refine ⟨by simp, ?_, ⟨E, env, 0, ?_, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp [HeadInterpretation.Admits, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors.heads]
  · simp only [CoverageReading.complex]
    complex_defined [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction, env, intValue?_eq_some_iff, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, E]
  · simp only [CoverageReading.complex]
    filter_upwards [base_0_complex, base_1_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReductionAsPrinted, rubi01_01_02_09Rule062LinearPowerTimesQuadraticBinomialPowerOverLinearReduction, env, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- The displayed result with the release selectors, without inferred pattern nonzero tests. -/
def rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors : CalculusRule :=
  { rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted with
    id := rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted.id ++ "OnWrittenSelectors"
    conditions := rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted.conditions.take 2 }

/-- The source is defined near zero under the release tests, but the written result divides by zero. -/
theorem rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [base_0_real, base_2_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The regular complex source at zero still gives a zero divisor in the written result. -/
theorem rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors_not_holds_complex :
    ¬ rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, env, intValue?_eq_some_iff]
  · filter_upwards [base_0_complex, base_2_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, env, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, env, intValue?_eq_some_iff]

/-- Lower one order instead of dividing by the affine determinant. -/
def rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors (.left (.left .factor (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1)))) "d" "e" (.var "x") (.var "m")

def rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

def rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors.heads : List HeadSemantics := []

/-- The determinant-free reduction covers the full written source. -/
theorem rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors.heads [rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  let r := rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors
  let E : HeadInterpretation ℝ := .none
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine ⟨by simp, ?_, ⟨E, env, 0, ?_, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp [HeadInterpretation.Admits, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors.heads]
  · simp only [CoverageReading.real]
    real_defined [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, E]
  · simp only [CoverageReading.real]
    filter_upwards [base_0_real, base_2_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, E, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

theorem rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The determinant-free reduction covers the full written source. -/
theorem rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors.heads [rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting] .complex := by
  let r := rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors
  let E : HeadInterpretation ℂ := .none
  let env : String → ℂ := fun s => if s = "m" then -2 else 1
  refine ⟨by simp, ?_, ⟨E, env, 0, ?_, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp [HeadInterpretation.Admits, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors.heads]
  · simp only [CoverageReading.complex]
    complex_defined [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, env, intValue?_eq_some_iff, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, E]
  · simp only [CoverageReading.complex]
    filter_upwards [base_0_complex, base_2_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReductionAsPrinted, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, env, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- The displayed result with the release selectors, without inferred pattern nonzero tests. -/
def rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors : CalculusRule :=
  { rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted with
    id := rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted.id ++ "OnWrittenSelectors"
    conditions := rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted.conditions.take 2 }

/-- The source is defined near zero under the release tests, but the written result divides by zero. -/
theorem rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [base_0_real, base_2_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The regular complex source at zero still gives a zero divisor in the written result. -/
theorem rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors_not_holds_complex :
    ¬ rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, env, intValue?_eq_some_iff]
  · filter_upwards [base_0_complex, base_2_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, env, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, env, intValue?_eq_some_iff]

/-- Lower one order instead of dividing by the affine determinant. -/
def rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors (.left .factor (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) "d" "e" (.var "x") (.var "m")

def rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

def rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors.heads : List HeadSemantics := []

/-- The determinant-free reduction covers the full written source. -/
theorem rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors.heads [rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  let r := rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors
  let E : HeadInterpretation ℝ := .none
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine ⟨by simp, ?_, ⟨E, env, 0, ?_, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp [HeadInterpretation.Admits, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors.heads]
  · simp only [CoverageReading.real]
    real_defined [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, E]
  · simp only [CoverageReading.real]
    filter_upwards [base_0_real, base_2_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, E, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

theorem rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The determinant-free reduction covers the full written source. -/
theorem rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors.heads [rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting] .complex := by
  let r := rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors
  let E : HeadInterpretation ℂ := .none
  let env : String → ℂ := fun s => if s = "m" then -2 else 1
  refine ⟨by simp, ?_, ⟨E, env, 0, ?_, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp [HeadInterpretation.Admits, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors.heads]
  · simp only [CoverageReading.complex]
    complex_defined [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, env, intValue?_eq_some_iff, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, E]
  · simp only [CoverageReading.complex]
    filter_upwards [base_0_complex, base_2_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, env, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- The displayed result with the release selectors, without inferred pattern nonzero tests. -/
def rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors : CalculusRule :=
  { rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted with
    id := rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.id ++ "OnWrittenSelectors"
    conditions := rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.conditions.take 5 }

noncomputable def rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors.heads : List HeadSemantics := rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.heads

/-- The source is defined near zero under the release tests, but the written result divides by zero. -/
theorem rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" then (1 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_ (h.2 E hE)
  · intro i hi
    simp [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff]
    intro z hz
    have hodd : (2 * z : ℤ) = 1 := by
      exact_mod_cast (show (2 : ℝ) * (z : ℝ) = 1 by linear_combination -2 * hz)
    omega
  · filter_upwards [base_0_real, base_2_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff]

/-- The regular complex source at zero still gives a zero divisor in the written result. -/
theorem rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors_not_holds_complex :
    ¬ rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then (1 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
    (by simpa only [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction, undefinedOnBranchCutsOf, undefinedAtZerosOf]
      using (h.2 E hE).2.2)
  · intro i hi
    simp [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
    intro z hz
    have hodd : (2 * z : ℤ) = 1 := by
      exact_mod_cast (show (2 : ℂ) * (z : ℂ) = 1 by linear_combination -2 * hz)
    omega
  · filter_upwards [base_0_complex, base_2_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff]

/-- Lower one order instead of dividing by the affine determinant. -/
def rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors (.left (.left .factor (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) "d" "e" (.var "x") (.var "m")

def rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The determinant-free reduction covers the full written source. -/
theorem rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors.heads [rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  let r := rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.real
      rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.heads by
      simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.heads,
        rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads,
        Heads.polynomialQuotient, Heads.polynomialRemainder])
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" then (1 / 2) else 1
  refine ⟨by simp, ?_, ⟨E, env, 0, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff]
    intro z hz
    have hodd : (2 * z : ℤ) = 1 := by
      exact_mod_cast (show (2 : ℝ) * (z : ℝ) = 1 by linear_combination -2 * hz)
    omega
  · simp only [CoverageReading.real]
    filter_upwards [base_0_real, base_2_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

theorem rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The determinant-free reduction covers the full written source. -/
theorem rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors.heads [rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting] .complex := by
  let r := rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex
      rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.heads by
      simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.heads,
        rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads,
        Heads.polynomialQuotient, Heads.polynomialRemainder])
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then (1 / 2) else 1
  refine ⟨by simp, ?_, ⟨E, env, 0, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.complex]
    complex_defined [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    intro z hz
    have hodd : (2 * z : ℤ) = 1 := by
      exact_mod_cast (show (2 : ℂ) * (z : ℂ) = 1 by linear_combination -2 * hz)
    omega
  · simp only [CoverageReading.complex]
    filter_upwards [base_0_complex, base_2_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

end OSR.Rubi
