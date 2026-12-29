module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules012To113
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules038To065OfQuadraticBinomialPower
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules091To116WithPowersOfLinear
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

private theorem half_not_int {K : Type} [NontriviallyNormedField K] [CharZero K]
    (j : ℤ) : (1 / 2 : K) ≠ j := fun h =>
  not_intCast_of_not_dvd 1 2 (by field_simp; norm_num) (by omega) ⟨j, h⟩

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
def rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:128"
    conditions := [.int (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)),
      .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)),
      .ne (.var "m") (.int (-1)),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -6 else if s = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample_real, affine_real] with v hv hl
    have habs : |v| < 1 := by
      by_contra! hn
      nlinarith [sq_abs v, mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ |v| + 1 by positivity)]
    real_defined [r, rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, Function.update, hv, hl, habs, habs.le, FieldInterpretation.real, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -6 else if s = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule052LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env]

/-- The written reduction with its original selectors. -/
def rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction with
    id := rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:173"
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
      .ge (.int (-2)) (.var "m"),
      .ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample_real, affine_real] with v hv hl
    have habs : |v| < 1 := by
      by_contra! hn
      nlinarith [sq_abs v, mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ |v| + 1 by positivity)]
    real_defined [r, rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction, env, Function.update, hv, hl, habs, habs.le, FieldInterpretation.real, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
    exact (intValue?_eq_some_iff _ _).2 (by norm_num)
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReductionAsPrinted, rubi01_01_02_09Rule107LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction, env]

/-- The written reduction with its original selectors. -/
def rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion with
    id := rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:175"
    conditions := [.nint (.var "n"),
      .nint (.var "p"),
      .gt (.int (-1)) (.var "p"),
      .gt (.var "n") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "e") (.int 0)] }

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "n" then 1 / 2 else if s = "p" then -(3 / 2) else if s = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real]
    exact ⟨fun j h => half_not_int j ((intValue?_eq_some_iff _ _).mp h),
      fun j h => neg_three_halves_not_int j ((intValue?_eq_some_iff _ _).mp h)⟩
  · filter_upwards [sample_real, affine_real] with v hv hl
    have habs : |v| < 1 := by
      by_contra! hn
      nlinarith [sq_abs v, mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ |v| + 1 by positivity)]
    real_defined [r, rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, Function.update, hv, hl, habs, habs.le, FieldInterpretation.real, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "n" then 1 / 2 else if s = "p" then -(3 / 2) else if s = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env]
    exact ⟨half_not_int, neg_three_halves_not_int⟩
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule109LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env]

/-- The written reduction with its original selectors. -/
def rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:178"
    conditions := [.int (.var "n"),
      .gt (.var "n") (.int 1),
      .gt (.int (-1)) (.var "m"),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

noncomputable def rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.heads : List HeadSemantics := rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" then 2 else if s = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_ (h.2 E hE)
  · intro i hi
    simp [r, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [sample_real, affine_real] with v hv hl
    have habs : |v| < 1 := by
      by_contra! hn
      nlinarith [sq_abs v, mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ |v| + 1 by positivity)]
    real_defined [r, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, Function.update, hv, hl, habs, habs.le, FieldInterpretation.real, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- The regular source around `0` does not remove the zero resultant in the written result. -/
theorem rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then 2 else if s = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
    (by simpa only [r, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction,
      undefinedOnBranchCutsOf, undefinedAtZerosOf] using (h.2 E hE).2.2)
  · intro i hi
    simp [r, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

end OSR.Rubi
