module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRule099
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To024WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules013To115
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules063To092WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules093To118WithPowersOfLinear
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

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

private theorem base_1_real : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + 2 * v + v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => 1 + 2 * v + v ^ 2) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_1_complex : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

/-- The written expression under its original selectors. -/
def rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:5"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
      .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "m" then -5 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [base_0_real, base_1_real] with v hL hQ
    real_defined [r, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · real_defined [r, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "m" then -5 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · complex_defined [r, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, intValue?_eq_some_iff]
  · filter_upwards [base_0_complex, base_1_complex] with v hL hQ
    complex_defined [r, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · complex_defined [r, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, intValue?_eq_some_iff]

private theorem base_2_real : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + 3 * v + 2 * v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => 1 + 3 * v + 2 * v ^ 2) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_2_complex : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + 3 * v + 2 * v ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + 3 * v + 2 * v ^ 2) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

/-- The written expression under its original selectors. -/
def rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction with
    id := rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:134"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .int (.var "n"),
      .gt (.int 0) (.var "n"),
      .int (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))),
      .gt (.int 0) (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))),
      .or (.nint (.var "n")) (.ge (.int 0) (.var "n")),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0)] }

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 3 else if s = "c" then 2 else if s = "n" then -2 else if s = "p" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [base_0_real, base_2_real] with v hL hQ
    real_defined [r, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 3 else if s = "c" then 2 else if s = "n" then -2 else if s = "p" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction, env, intValue?_eq_some_iff]
  · filter_upwards [base_0_complex, base_2_complex] with v hL hQ
    complex_defined [r, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction, env, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction, env, intValue?_eq_some_iff]

private theorem base_3_real : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + v + v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => 1 + v + v ^ 2) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_3_complex : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + v + v ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + v + v ^ 2) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

/-- The written expression under its original selectors. -/
def rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction with
    id := rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:167"
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
      .ge (.int (-2)) (.var "m"),
      .ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted, rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted, rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [base_0_real, base_3_real] with v hL hQ
    real_defined [r, rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted, rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted, rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted, rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted, rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction, env, intValue?_eq_some_iff]
  · filter_upwards [base_0_complex, base_3_complex] with v hL hQ
    complex_defined [r, rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted, rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction, env, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted, rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction, env, intValue?_eq_some_iff]

/-- The written expression under its original selectors. -/
def rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:89"
    conditions := [.int (.var "p"),
      .gt (.var "p") (.int 0),
      .int (.app2 .mul (.int 2) (.var "m")),
      .gt (.int (-2)) (.app2 .mul (.int 2) (.var "m")),
      .nint (.var "n"),
      .or (.or (.ne (.var "m") (.int (-2))) (.ne (.var "p") (.int 1))) (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

noncomputable def rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads : List HeadSemantics := rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction.heads

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" then (1 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_ (h.2 E hE)
  · intro i hi
    simp [r, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff]
    intro z hz
    have hodd : (2 * z : ℤ) = 1 := by
      exact_mod_cast (show (2 : ℝ) * (z : ℝ) = 1 by linear_combination -2 * hz)
    omega
  · filter_upwards [base_0_real, base_3_real] with v hL hQ
    real_defined [r, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff]

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then (1 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
    (by simpa only [r, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction, undefinedOnBranchCutsOf, undefinedAtZerosOf]
      using (h.2 E hE).2.2)
  · intro i hi
    simp [r, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff]
    intro z hz
    have hodd : (2 * z : ℤ) = 1 := by
      exact_mod_cast (show (2 : ℂ) * (z : ℂ) = 1 by linear_combination -2 * hz)
    omega
  · filter_upwards [base_0_complex, base_3_complex] with v hL hQ
    complex_defined [r, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff]

/-- The written substitution under its original selectors. -/
def rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitution with
    id := rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitution.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:165"
    conditions := [.ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The written residual integrand has no value at a regular source point. -/
theorem rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted
  let env : String → ℝ := fun s => 1
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl env 0 ?_ ?_
    r.integrals.head! (by simp [r, rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitution, List.head!]) ?_
  · real_defined [r, rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitution, env, FieldInterpretation.real, PowerExtension.real]
  · have hL : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + v :=
      (show ContinuousAt (fun v : ℝ => 1 + v) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))
    have hQ : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + v + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 1 + v + v ^ 2) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hL, hQ] with v hL hQ
    real_defined [r, rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitution, env, FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff, hL, hQ, (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne']
  · real_defined [r, rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitution, env, FieldInterpretation.real, PowerExtension.real, Function.update, List.head!, List.lookup, substitutedValueAtWithPowers, complex_sqrt_four, sqrt_four_real, complex_sqrt_eq_zero, complex_sqrt_sixteen]

/-- The original selectors, without the added result-cut restrictions on the source. -/
def rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm with
    id := rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:161"
    offCutComplex := []
    conditions := [.ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

noncomputable def rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted.heads : List HeadSemantics := rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm.heads

/-- The written closed form has no value at a regular source point. -/
theorem rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted.heads .complex := by


  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "a" then -3 else if s = "b" then 2 else if s = "d" then -1 else if s = "f" then -1 else 1
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have hz : ¬ r.HoldsOnDomain I P (HasValueOffCuts I P .complex r.varyingVariables) (ConditionHoldsWithPrincipalValues I P .complex) r.body := by
    refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 2 ?_ ?_ ?_
    · complex_defined [r, rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted, rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm, env, I, P, DefinedWithPowers, ConditionHoldsWithPowers, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    · have hL : ∀ᶠ v in 𝓝 (2 : ℂ), -1 + v ∈ Complex.slitPlane :=
        (show ContinuousAt (fun v : ℂ => -1 + v) 2 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
      have hQ : ∀ᶠ v in 𝓝 (2 : ℂ), -3 + 2 * v + v ^ 2 ∈ Complex.slitPlane :=
        (show ContinuousAt (fun v : ℂ => -3 + 2 * v + v ^ 2) 2 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
      filter_upwards [hL, hQ] with v hL hQ
      complex_defined [r, rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted, rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm, env, I, P, DefinedWithPowers, ConditionHoldsWithPowers, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, intValue?_eq_some_iff, hL, hQ, complex_sqrt_eq_zero, Complex.slitPlane_ne_zero hL, Complex.slitPlane_ne_zero hQ]
    · complex_defined [r, rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted, rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm, env, I, P, DefinedWithPowers, ConditionHoldsWithPowers, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, List.head!, List.lookup, substitutedValueAtWithPowers, complex_sqrt_four, sqrt_four_real, complex_sqrt_eq_zero, complex_sqrt_sixteen]
  exact hz (by simpa only [r, rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormAsPrinted, rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm, undefinedOnBranchCutsOf, undefinedAtZerosOf] using (h.2 E hE).2.2)

end OSR.Rubi
