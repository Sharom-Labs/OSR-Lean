module

public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules003To022OfXPowerTimesPowersOfQuadraticBinomialAndQuartic
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section

/-!
# Two failures of the written even-quartic reductions

The release permits a stationary quadratic binomial. Its value is one in
these witnesses, although the printed coefficient divides by a power of its
zero slope. A separate witness with nonzero slope and zero quartic evaluation
only uses the convention excluding zero bases for variable-order powers.

The repaired recurrence lowers the quartic order without evaluating the
quartic at the quadratic pole or dividing by the quadratic slope.
-/

namespace OSR.Rubi

open OSR.Toolkit.BinomialOrderSplitting

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem base_0_real : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < v :=
  (show ContinuousAt (fun v : ℝ => v) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_0_complex : ∀ᶠ v in 𝓝 (1 : ℂ), v ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => v) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

private theorem base_2_real : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < 1 + v ^ 4 :=
  (show ContinuousAt (fun v : ℝ => 1 + v ^ 4) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_2_complex : ∀ᶠ v in 𝓝 (1 : ℂ), 1 + v ^ 4 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + v ^ 4) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

/-- The written formula and its original mathematical selectors. -/
def rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction with
    id := rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:12"
    provenance := OSR.Rubi.Stated.Common.releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#12"
    conditions := rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.conditions.take 6 }

/-- With `e=0`, `m=4`, `q=-2` and the other coefficients one, the source
is regular at `x=1` while the written result divides by zero. -/
theorem rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "m" then 4 else if s = "q" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real, base_2_real] with v h0 h2
    real_defined [r, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h2, h2.ne']
  · intro Φ
    real_defined [r, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- With `e=0`, `m=4`, `q=-2` and the other coefficients one, the source
is regular at `x=1` while the written result divides by zero. -/
theorem rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "e" then 0 else if s = "m" then 4 else if s = "q" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env]
  · filter_upwards [base_0_complex, base_2_complex] with v h0 h2
    complex_defined [r, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h2, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env]

/-- The written formula and its original mathematical selectors. -/
def rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction with
    id := rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:14"
    provenance := OSR.Rubi.Stated.Common.releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#14"
    conditions := rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.conditions.take 6 }

/-- With `e=0`, `m=-2`, `q=-2` and the other coefficients one, the source
is regular at `x=1` while the written result divides by zero. -/
theorem rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "m" then -2 else if s = "q" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real, base_2_real] with v h0 h2
    real_defined [r, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h2, h2.ne']
  · intro Φ
    real_defined [r, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- With `e=0`, `m=-2`, `q=-2` and the other coefficients one, the source
is regular at `x=1` while the written result divides by zero. -/
theorem rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "e" then 0 else if s = "m" then -2 else if s = "q" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env]
  · filter_upwards [base_0_complex, base_2_complex] with v h0 h2
    complex_defined [r, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h2, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env]

private theorem base_0_real_at_two : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < v :=
  (show ContinuousAt (fun v : ℝ => v) 2 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_0_complex_at_two : ∀ᶠ v in 𝓝 (2 : ℂ), v ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => v) 2 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

private theorem base_2_real_at_two : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v ^ 4 :=
  (show ContinuousAt (fun v : ℝ => -1 + v ^ 4) 2 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_2_complex_at_two : ∀ᶠ v in 𝓝 (2 : ℂ), -1 + v ^ 4 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => -1 + v ^ 4) 2 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

private theorem base_1_real_at_two : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < 1 + v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => 1 + v ^ 2) 2 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_1_complex_at_two : ∀ᶠ v in 𝓝 (2 : ℂ), 1 + v ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + v ^ 2) 2 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

/-- At `a = -1`, `d = e = c = 1`, the written positive integral
power of the zero evaluation is excluded by the domain convention. -/
theorem rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted_not_holds_real_at_zero_evaluation :
    ¬ rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "a" then -1 else if s = "m" then 4 else if s = "q" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real_at_two, base_1_real_at_two, base_2_real_at_two] with v h0 h1 h2
    real_defined [r, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne', h2, h2.ne']
  · intro Φ
    real_defined [r, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `a = -1`, `d = e = c = 1`, the written positive integral
power of the zero evaluation is excluded by the domain convention. -/
theorem rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted_not_holds_complex_at_zero_evaluation :
    ¬ rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "a" then -1 else if s = "m" then 4 else if s = "q" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env]
  · filter_upwards [base_0_complex_at_two, base_1_complex_at_two, base_2_complex_at_two] with v h0 h1 h2
    complex_defined [r, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1, h2, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env]

/-- At `a = -1`, `d = e = c = 1`, the written positive integral
power of the zero evaluation is excluded by the domain convention. -/
theorem rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted_not_holds_real_at_zero_evaluation :
    ¬ rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "a" then -1 else if s = "m" then -2 else if s = "q" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real_at_two, base_1_real_at_two, base_2_real_at_two] with v h0 h1 h2
    real_defined [r, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne', h2, h2.ne']
  · intro Φ
    real_defined [r, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At `a = -1`, `d = e = c = 1`, the written positive integral
power of the zero evaluation is excluded by the domain convention. -/
theorem rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted_not_holds_complex_at_zero_evaluation :
    ¬ rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "a" then -1 else if s = "m" then -2 else if s = "q" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env]
  · filter_upwards [base_0_complex_at_two, base_1_complex_at_two, base_2_complex_at_two] with v h0 h1 h2
    complex_defined [r, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1, h2, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env]

abbrev evenQuarticCoordinate := Expr.pow (.var "x") (.int 4)
abbrev evenQuarticSlot : ProductContext := .right
  (.app2 .mul (.pow (.var "x") (.var "m"))
    (.pow (binomial "d" "e" (.pow (.var "x") (.int 2))) (.var "q"))) .factor

local macro "coverage_complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, HeadInterpretation.none,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

/-- Lower the quartic order by one without any coefficient divisor. -/
def rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting : CalculusRule :=
  { splitOrder rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted evenQuarticSlot "a" "c" evenQuarticCoordinate (.var "p") with
    id := rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.id ++ "ByBinomialOrderSplitting"
    conditions := rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.conditions
    result := .app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.var "c") (.var "I2"))
    legacyId := rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.legacyId }

def rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting_holds_real :
    rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads
      rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real (r := rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted) (C := evenQuarticSlot) (X := evenQuarticCoordinate) (Q := .var "p")
    (c := "a") (d := "c") ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted_covered_by_variants_real :
    rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.CoveredByVariants [] [rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting] .real := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "m" then 4 else if s = "q" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · real_defined [CoverageReading.real, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, HeadInterpretation.none]
  · filter_upwards [base_0_real, base_2_real] with v h0 h2
    real_defined [CoverageReading.real, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, Function.update, h0, h0.ne', h2, h2.ne', FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, HeadInterpretation.none]
  · intro E _ ρ t h
    exact ⟨rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting, by simp, h.1, h.2⟩

theorem rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting_holds_complex :
    rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads
      rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex (r := rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted) (C := evenQuarticSlot) (X := evenQuarticCoordinate) (Q := .var "p")
    (c := "a") (d := "c") ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

theorem rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.CoveredByVariants [] [rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting] .complex := by
  let env : String → ℂ := fun s => if s = "e" then 0 else if s = "m" then 4 else if s = "q" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · coverage_complex_defined [CoverageReading.complex, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env]
  · filter_upwards [base_0_complex, base_2_complex] with v h0 h2
    coverage_complex_defined [CoverageReading.complex, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h2, Complex.slitPlane_ne_zero h2]
  · intro E _ ρ t h
    exact ⟨rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting, by simp, h.1, h.2⟩

/-- Lower the quartic order by one without any coefficient divisor. -/
def rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting : CalculusRule :=
  { splitOrder rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted evenQuarticSlot "a" "c" evenQuarticCoordinate (.var "p") with
    id := rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.id ++ "ByBinomialOrderSplitting"
    conditions := rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.conditions
    result := .app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.var "c") (.var "I2"))
    legacyId := rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.legacyId }

def rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting_holds_real :
    rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads
      rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real (r := rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted) (C := evenQuarticSlot) (X := evenQuarticCoordinate) (Q := .var "p")
    (c := "a") (d := "c") ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted_covered_by_variants_real :
    rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.CoveredByVariants [] [rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting] .real := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "m" then -2 else if s = "q" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · real_defined [CoverageReading.real, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, HeadInterpretation.none]
  · filter_upwards [base_0_real, base_2_real] with v h0 h2
    real_defined [CoverageReading.real, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, Function.update, h0, h0.ne', h2, h2.ne', FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, HeadInterpretation.none]
  · intro E _ ρ t h
    exact ⟨rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting, by simp, h.1, h.2⟩

theorem rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting_holds_complex :
    rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads
      rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex (r := rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted) (C := evenQuarticSlot) (X := evenQuarticCoordinate) (Q := .var "p")
    (c := "a") (d := "c") ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

theorem rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.CoveredByVariants [] [rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting] .complex := by
  let env : String → ℂ := fun s => if s = "e" then 0 else if s = "m" then -2 else if s = "q" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · coverage_complex_defined [CoverageReading.complex, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env]
  · filter_upwards [base_0_complex, base_2_complex] with v h0 h2
    coverage_complex_defined [CoverageReading.complex, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h2, Complex.slitPlane_ne_zero h2]
  · intro E _ ρ t h
    exact ⟨rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting, by simp, h.1, h.2⟩

end OSR.Rubi
