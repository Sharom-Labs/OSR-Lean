module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To027WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules038To065OfQuadraticBinomialPower
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.Algebraic
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# The written reductions at a common root

The factors `1 + x` and `1 − x²` share a root at `-1`.
The resultant in the written formula is zero, but the source is regular near `0`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem sample_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + -v ^ 2 := by
  have h : ContinuousAt (fun v : ℝ => 1 + -v ^ 2) 0 := by fun_prop
  exact h.eventually (lt_mem_nhds (by norm_num))

private theorem sample_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + -v ^ 2 ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun v : ℂ => 1 + -v ^ 2) 0 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

private theorem neg_three_halves_not_int {K : Type} [NontriviallyNormedField K] [CharZero K]
    (j : ℤ) : -(3 / 2 : K) ≠ j := fun h =>
  not_intCast_of_not_dvd (-3) 2 (by field_simp; norm_num) (by omega) ⟨j, h⟩

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem affine_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem affine_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

/-- The written reduction with its original selectors. -/
def rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction with
    id := rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:99"
    conditions := [.rat (.var "m"),
      .nint (.var "m"),
      .gt (.int (-1)) (.var "m"),
      .ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -(3 / 2) else if s = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real]
    exact ⟨⟨(-3 / 2 : ℚ), by norm_num⟩, fun j h => neg_three_halves_not_int j ((intValue?_eq_some_iff _ _).mp h)⟩
  · filter_upwards [sample_real, affine_real] with v hv hl
    have habs : |v| < 1 := by
      by_contra! hn
      nlinarith [sq_abs v, mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ |v| + 1 by positivity)]
    real_defined [r, rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction, env, Function.update, hv, hl, habs, habs.le, FieldInterpretation.real, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -(3 / 2) else if s = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction, env]
    exact ⟨⟨(-3 / 2 : ℚ), by norm_num⟩, neg_three_halves_not_int⟩
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction, env]

/-- The written reduction with its original selectors. -/
def rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:119"
    conditions := [.gt (.var "p") (.int 0),
      .gt (.int (-2)) (.var "m"),
      .gt (.int 0) (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))),
      .or (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)),
      .ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -3 else if s = "p" then 1 else if s = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample_real, affine_real] with v hv hl
    have habs : |v| < 1 := by
      by_contra! hn
      nlinarith [sq_abs v, mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ |v| + 1 by positivity)]
    real_defined [r, rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, Function.update, hv, hl, habs, habs.le, FieldInterpretation.real, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -3 else if s = "p" then 1 else if s = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env]

/-- The written reduction with its original selectors. -/
def rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m:49"
    conditions := [.gt (.int (-1)) (.var "p"),
      .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m"))),
      .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p"))),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -2 else if s = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample_real, affine_real] with v hv hl
    have habs : |v| < 1 := by
      by_contra! hn
      nlinarith [sq_abs v, mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ |v| + 1 by positivity)]
    real_defined [r, rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, Function.update, hv, hl, habs, habs.le, FieldInterpretation.real, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -2 else if s = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env]

/-- The written reduction with its original selectors. -/
def rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m:51"
    conditions := [.gt (.int (-1)) (.var "m"),
      .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m"))),
      .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p"))),
      .ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample_real, affine_real] with v hv hl
    have habs : |v| < 1 := by
      by_contra! hn
      nlinarith [sq_abs v, mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ |v| + 1 by positivity)]
    real_defined [r, rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, Function.update, hv, hl, habs, habs.le, FieldInterpretation.real, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env]

end OSR.Rubi
