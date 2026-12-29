module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules021To040OfTwoPowersOfLinearAndQuadraticPower
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Both affine factors share the quadratic roots

The first affine root has already been matched. The second may match too,
so the coefficient dividing by its mismatch is not defined. The witnesses
use a regular source neighborhood of `x = 2`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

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

/-- The written rule under its original selectors. -/
def rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReduction with
    id := rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:28"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .nint (.var "p"),
      .eq (.app2 .add (.var "m") (.var "p")) (.int 0),
      .gt (.int (-1)) (.var "n"),
      .int (.app2 .mul (.int 2) (.var "p")),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -(1 / 2) else if s = "n" then -2
    else if s = "p" then 1 / 2 else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    exact odd_half_ne_int (v := (1 / 2 : ℝ)) 1 (by decide) (by norm_num)
  · have cu : ContinuousAt (fun v : ℝ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℝ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℝ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v := cu.eventually (lt_mem_nhds (by norm_num))
    have hv : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < 2 + v := cv.eventually (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -2 + v + v ^ 2 := cq.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hu, hv, hq] with v hu hv hq
    real_defined [r, rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReduction, env, Function.update, hu, hv, hq, hu.ne', hv.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -(1 / 2) else if s = "n" then -2
    else if s = "p" then 1 / 2 else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReduction, env]
    exact odd_half_ne_int (v := (1 / 2 : ℂ)) 1 (by decide) (by norm_num)
  · have cu : ContinuousAt (fun v : ℂ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℂ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℂ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v) ∈ Complex.slitPlane := cu.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hv : ∀ᶠ v in 𝓝 (2 : ℂ), (2 + v) ∈ Complex.slitPlane := cv.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (2 : ℂ), (-2 + v + v ^ 2) ∈ Complex.slitPlane := cq.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hu, hv, hq] with v hu hv hq
    complex_defined [r, rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReduction, env, hu, hv, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hq]
  · intro Φ
    complex_defined [r, rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReduction, env]

/-- The written rule under its original selectors. -/
def rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReduction with
    id := rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:29"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .nint (.var "p"),
      .eq (.app2 .add (.var "m") (.var "p")) (.int 0),
      .gt (.int (-1)) (.var "n"),
      .int (.app2 .mul (.int 2) (.var "p")),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -(1 / 2) else if s = "n" then -2
    else if s = "p" then 1 / 2 else if s = "a" then -1 else if s = "d" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    exact odd_half_ne_int (v := (1 / 2 : ℝ)) 1 (by decide) (by norm_num)
  · have cu : ContinuousAt (fun v : ℝ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℝ => 1 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℝ => -1 + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v := cu.eventually (lt_mem_nhds (by norm_num))
    have hv : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < 1 + v := cv.eventually (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v ^ 2 := cq.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hu, hv, hq] with v hu hv hq
    real_defined [r, rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, Function.update, hu, hv, hq, hu.ne', hv.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -(1 / 2) else if s = "n" then -2
    else if s = "p" then 1 / 2 else if s = "a" then -1 else if s = "d" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReduction, env]
    exact odd_half_ne_int (v := (1 / 2 : ℂ)) 1 (by decide) (by norm_num)
  · have cu : ContinuousAt (fun v : ℂ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℂ => 1 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℂ => -1 + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v) ∈ Complex.slitPlane := cu.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hv : ∀ᶠ v in 𝓝 (2 : ℂ), (1 + v) ∈ Complex.slitPlane := cv.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v ^ 2) ∈ Complex.slitPlane := cq.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hu, hv, hq] with v hu hv hq
    complex_defined [r, rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, hu, hv, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hq]
  · intro Φ
    complex_defined [r, rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReduction, env]

/-- The written rule under its original selectors. -/
def rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReduction with
    id := rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:34"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .nint (.var "p"),
      .eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
      .gt (.int (-1)) (.var "n"),
      .int (.app2 .mul (.int 2) (.var "p")),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then 1 / 2 else if s = "n" then -2
    else if s = "p" then 1 / 2 else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    exact odd_half_ne_int (v := (1 / 2 : ℝ)) 1 (by decide) (by norm_num)
  · have cu : ContinuousAt (fun v : ℝ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℝ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℝ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v := cu.eventually (lt_mem_nhds (by norm_num))
    have hv : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < 2 + v := cv.eventually (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -2 + v + v ^ 2 := cq.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hu, hv, hq] with v hu hv hq
    real_defined [r, rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReduction, env, Function.update, hu, hv, hq, hu.ne', hv.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then 1 / 2 else if s = "n" then -2
    else if s = "p" then 1 / 2 else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReduction, env]
    exact odd_half_ne_int (v := (1 / 2 : ℂ)) 1 (by decide) (by norm_num)
  · have cu : ContinuousAt (fun v : ℂ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℂ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℂ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v) ∈ Complex.slitPlane := cu.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hv : ∀ᶠ v in 𝓝 (2 : ℂ), (2 + v) ∈ Complex.slitPlane := cv.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (2 : ℂ), (-2 + v + v ^ 2) ∈ Complex.slitPlane := cq.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hu, hv, hq] with v hu hv hq
    complex_defined [r, rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReduction, env, hu, hv, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hq]
  · intro Φ
    complex_defined [r, rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReduction, env]

/-- The written rule under its original selectors. -/
def rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReduction with
    id := rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:35"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .nint (.var "p"),
      .eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
      .gt (.int (-1)) (.var "n"),
      .int (.app2 .mul (.int 2) (.var "p")),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then 1 / 2 else if s = "n" then -2
    else if s = "p" then 1 / 2 else if s = "a" then -1 else if s = "d" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    exact odd_half_ne_int (v := (1 / 2 : ℝ)) 1 (by decide) (by norm_num)
  · have cu : ContinuousAt (fun v : ℝ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℝ => 1 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℝ => -1 + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v := cu.eventually (lt_mem_nhds (by norm_num))
    have hv : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < 1 + v := cv.eventually (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v ^ 2 := cq.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hu, hv, hq] with v hu hv hq
    real_defined [r, rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, Function.update, hu, hv, hq, hu.ne', hv.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then 1 / 2 else if s = "n" then -2
    else if s = "p" then 1 / 2 else if s = "a" then -1 else if s = "d" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReduction, env]
    exact odd_half_ne_int (v := (1 / 2 : ℂ)) 1 (by decide) (by norm_num)
  · have cu : ContinuousAt (fun v : ℂ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℂ => 1 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℂ => -1 + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v) ∈ Complex.slitPlane := cu.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hv : ∀ᶠ v in 𝓝 (2 : ℂ), (1 + v) ∈ Complex.slitPlane := cv.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v ^ 2) ∈ Complex.slitPlane := cq.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hu, hv, hq] with v hu hv hq
    complex_defined [r, rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, hu, hv, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hq]
  · intro Φ
    complex_defined [r, rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReduction, env]

end OSR.Rubi
