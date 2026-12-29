module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules001To020OfTwoPowersOfLinearAndQuadraticPower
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
def rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:16"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .nint (.var "p"),
      .eq (.app2 .add (.var "m") (.var "p")) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 2))) (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -(1 / 2) else if s = "n" then -(5 / 2)
    else if s = "p" then 1 / 2 else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 2 ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    exact odd_half_ne_int (v := (1 / 2 : ℝ)) 1 (by decide) (by norm_num)
  · have cu : ContinuousAt (fun v : ℝ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℝ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℝ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v := cu.eventually (lt_mem_nhds (by norm_num))
    have hv : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < 2 + v := cv.eventually (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -2 + v + v ^ 2 := cq.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hu, hv, hq] with v hu hv hq
    real_defined [r, rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm, env, Function.update, hu, hv, hq, hu.ne', hv.ne', hq.ne']
  · real_defined [r, rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -(1 / 2) else if s = "n" then -(5 / 2)
    else if s = "p" then 1 / 2 else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 2 ?_ ?_ ?_
  · complex_defined [r, rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm, env]
    exact odd_half_ne_int (v := (1 / 2 : ℂ)) 1 (by decide) (by norm_num)
  · have cu : ContinuousAt (fun v : ℂ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℂ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℂ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v) ∈ Complex.slitPlane := cu.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hv : ∀ᶠ v in 𝓝 (2 : ℂ), (2 + v) ∈ Complex.slitPlane := cv.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (2 : ℂ), (-2 + v + v ^ 2) ∈ Complex.slitPlane := cq.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hu, hv, hq] with v hu hv hq
    complex_defined [r, rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm, env, hu, hv, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hq]
  · complex_defined [r, rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm, env]

/-- The written rule under its original selectors. -/
def rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAsPrinted : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm with
    id := rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:17"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .nint (.var "p"),
      .eq (.app2 .add (.var "m") (.var "p")) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 2))) (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -(1 / 2) else if s = "n" then -(5 / 2)
    else if s = "p" then 1 / 2 else if s = "a" then -1 else if s = "d" then -1 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 2 ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    exact odd_half_ne_int (v := (1 / 2 : ℝ)) 1 (by decide) (by norm_num)
  · have cu : ContinuousAt (fun v : ℝ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℝ => 1 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℝ => -1 + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v := cu.eventually (lt_mem_nhds (by norm_num))
    have hv : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < 1 + v := cv.eventually (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v ^ 2 := cq.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hu, hv, hq] with v hu hv hq
    real_defined [r, rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm, env, Function.update, hu, hv, hq, hu.ne', hv.ne', hq.ne']
  · real_defined [r, rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -(1 / 2) else if s = "n" then -(5 / 2)
    else if s = "p" then 1 / 2 else if s = "a" then -1 else if s = "d" then -1 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 2 ?_ ?_ ?_
  · complex_defined [r, rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm, env]
    exact odd_half_ne_int (v := (1 / 2 : ℂ)) 1 (by decide) (by norm_num)
  · have cu : ContinuousAt (fun v : ℂ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℂ => 1 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℂ => -1 + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v) ∈ Complex.slitPlane := cu.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hv : ∀ᶠ v in 𝓝 (2 : ℂ), (1 + v) ∈ Complex.slitPlane := cv.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v ^ 2) ∈ Complex.slitPlane := cq.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hu, hv, hq] with v hu hv hq
    complex_defined [r, rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm, env, hu, hv, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hq]
  · complex_defined [r, rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm, env]

/-- The written rule under its original selectors. -/
def rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction with
    id := rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:24"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .nint (.var "p"),
      .eq (.app2 .add (.var "m") (.var "p")) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .rat (.var "n"),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then 3 / 2 else if s = "n" then 1
    else if s = "p" then -(3 / 2) else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    exact ⟨odd_half_ne_int (v := (-(3 / 2) : ℝ)) (-3) (by decide) (by norm_num), ⟨1, by norm_num⟩⟩
  · have cu : ContinuousAt (fun v : ℝ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℝ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℝ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v := cu.eventually (lt_mem_nhds (by norm_num))
    have hv : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < 2 + v := cv.eventually (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -2 + v + v ^ 2 := cq.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hu, hv, hq] with v hu hv hq
    real_defined [r, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, env, Function.update, hu, hv, hq, hu.ne', hv.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then 3 / 2 else if s = "n" then 1
    else if s = "p" then -(3 / 2) else if s = "a" then -2 else if s = "d" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, env]
    exact ⟨odd_half_ne_int (v := (-(3 / 2) : ℂ)) (-3) (by decide) (by norm_num), ⟨1, by norm_num⟩⟩
  · have cu : ContinuousAt (fun v : ℂ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℂ => 2 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℂ => -2 + v + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v) ∈ Complex.slitPlane := cu.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hv : ∀ᶠ v in 𝓝 (2 : ℂ), (2 + v) ∈ Complex.slitPlane := cv.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (2 : ℂ), (-2 + v + v ^ 2) ∈ Complex.slitPlane := cq.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hu, hv, hq] with v hu hv hq
    complex_defined [r, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, env, hu, hv, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hq]
  · intro Φ
    complex_defined [r, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, env]

/-- The written rule under its original selectors. -/
def rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction with
    id := rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:25"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .nint (.var "p"),
      .eq (.app2 .add (.var "m") (.var "p")) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .rat (.var "n"),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then 3 / 2 else if s = "n" then 1
    else if s = "p" then -(3 / 2) else if s = "a" then -1 else if s = "d" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    exact ⟨odd_half_ne_int (v := (-(3 / 2) : ℝ)) (-3) (by decide) (by norm_num), ⟨1, by norm_num⟩⟩
  · have cu : ContinuousAt (fun v : ℝ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℝ => 1 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℝ => -1 + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v := cu.eventually (lt_mem_nhds (by norm_num))
    have hv : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < 1 + v := cv.eventually (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (2 : ℝ), 0 < -1 + v ^ 2 := cq.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hu, hv, hq] with v hu hv hq
    real_defined [r, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, Function.update, hu, hv, hq, hu.ne', hv.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- Both affine factors can match the two quadratic roots, making the written result undefined. -/
theorem rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then 3 / 2 else if s = "n" then 1
    else if s = "p" then -(3 / 2) else if s = "a" then -1 else if s = "d" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, env]
    exact ⟨odd_half_ne_int (v := (-(3 / 2) : ℂ)) (-3) (by decide) (by norm_num), ⟨1, by norm_num⟩⟩
  · have cu : ContinuousAt (fun v : ℂ => -1 + v) 2 := by fun_prop
    have cv : ContinuousAt (fun v : ℂ => 1 + v) 2 := by fun_prop
    have cq : ContinuousAt (fun v : ℂ => -1 + v ^ 2) 2 := by fun_prop
    have hu : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v) ∈ Complex.slitPlane := cu.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hv : ∀ᶠ v in 𝓝 (2 : ℂ), (1 + v) ∈ Complex.slitPlane := cv.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (2 : ℂ), (-1 + v ^ 2) ∈ Complex.slitPlane := cq.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hu, hv, hq] with v hu hv hq
    complex_defined [r, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, hu, hv, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hq]
  · intro Φ
    complex_defined [r, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, env]

end OSR.Rubi
