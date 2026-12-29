module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules003To022OfXPowerTimesPowersOfQuadraticBinomialAndQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedVersion4_16Rules044To066OfXPowerWithQuadraticBinomialAndQuartic
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.Algebraic
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Vanishing divisors in written reductions

The source stays regular on a neighborhood of the witness.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem half_not_int {K : Type} [NontriviallyNormedField K] [CharZero K]
    (k : ℤ) (h : (-(3 / 2) : K) = k) : False :=
  not_intCast_of_not_dvd (-3) 2 (by field_simp; norm_num) (by omega) ⟨k, h⟩

private theorem base_0_real : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < v :=
  (show ContinuousAt (fun v : ℝ => v) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_0_complex : ∀ᶠ v in 𝓝 (1 : ℂ), v ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => v) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

private theorem base_1_real : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < 1 + v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => 1 + v ^ 2) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_1_complex : ∀ᶠ v in 𝓝 (1 : ℂ), 1 + v ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + v ^ 2) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

private theorem base_2_real : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < 1 + 3 * v ^ 2 + 2 * v ^ 4 :=
  (show ContinuousAt (fun v : ℝ => 1 + 3 * v ^ 2 + 2 * v ^ 4) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_2_complex : ∀ᶠ v in 𝓝 (1 : ℂ), 1 + 3 * v ^ 2 + 2 * v ^ 4 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + 3 * v ^ 2 + 2 * v ^ 4) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

/-- The written formula and its original mathematical selectors. -/
def rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction with
    id := rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:15"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .int (.var "p"),
      .gt (.var "p") (.int 0),
      .int (.var "q"),
      .gt (.int (-1)) (.var "q"),
      .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
      .gt (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 3 else if s = "c" then 2 else if s = "m" then 2 else if s = "q" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real, base_1_real, base_2_real] with v h0 h1 h2
    real_defined [r, rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne', h2, h2.ne']
  · intro Φ
    real_defined [r, rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 3 else if s = "c" then 2 else if s = "m" then 2 else if s = "q" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env]
  · filter_upwards [base_0_complex, base_1_complex, base_2_complex] with v h0 h1 h2
    complex_defined [r, rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1, h2, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env]

/-- The written formula and its original mathematical selectors. -/
def rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction with
    id := rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:17"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .int (.var "p"),
      .gt (.var "p") (.int 0),
      .int (.var "q"),
      .gt (.int (-1)) (.var "q"),
      .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
      .gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 3 else if s = "c" then 2 else if s = "m" then -2 else if s = "q" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real, base_1_real, base_2_real] with v h0 h1 h2
    real_defined [r, rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne', h2, h2.ne']
  · intro Φ
    real_defined [r, rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 3 else if s = "c" then 2 else if s = "m" then -2 else if s = "q" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env]
  · filter_upwards [base_0_complex, base_1_complex, base_2_complex] with v h0 h1 h2
    complex_defined [r, rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1, h2, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env]

/-- The written formula and its original mathematical selectors. -/
def rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion with
    id := rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:47"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .nint (.var "q"),
      .gt (.int (-1)) (.var "q"),
      .gt (.var "m") (.int 1),
      .ge (.int 3) (.var "m"),
      .ne (.var "f") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 3 else if s = "c" then 2 else if s = "m" then 2 else if s = "q" then (-3 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    exact half_not_int
  · filter_upwards [base_0_real, base_1_real, base_2_real] with v h0 h1 h2
    real_defined [r, rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne', h2, h2.ne']
  · intro Φ
    real_defined [r, rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 3 else if s = "c" then 2 else if s = "m" then 2 else if s = "q" then (-3 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, env]
    exact half_not_int
  · filter_upwards [base_0_complex, base_1_complex, base_2_complex] with v h0 h1 h2
    complex_defined [r, rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1, h2, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, env]

/-- The written formula and its original mathematical selectors. -/
def rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with
    id := rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:59"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .gt (.var "m") (.int 2),
      .ne (.var "f") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "e") (.int 0)] }

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 3 else if s = "c" then 2 else if s = "m" then 4 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real, base_1_real, base_2_real] with v h0 h1 h2
    real_defined [r, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne', h2, h2.ne']
  · intro Φ
    real_defined [r, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 3 else if s = "c" then 2 else if s = "m" then 4 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, env]
  · filter_upwards [base_0_complex, base_1_complex, base_2_complex] with v h0 h1 h2
    complex_defined [r, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1, h2, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, env]

/-- The written formula and its original mathematical selectors. -/
def rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with
    id := rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:61"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .gt (.var "m") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "e") (.int 0)] }

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 3 else if s = "c" then 2 else if s = "m" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real, base_1_real, base_2_real] with v h0 h1 h2
    real_defined [r, rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne', h2, h2.ne']
  · intro Φ
    real_defined [r, rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 3 else if s = "c" then 2 else if s = "m" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, env]
  · filter_upwards [base_0_complex, base_1_complex, base_2_complex] with v h0 h1 h2
    complex_defined [r, rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1, h2, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, env]

end OSR.Rubi
