module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules065To103OfXPowerWithFurtherReductions
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Composite binomial and trinomial powers at a common root

Put `n = 1`, `n2 = 2`. The two bases share a root but are positive at `1`.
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

/-- The written reduction with its original selectors. -/
def rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansion with
    id := rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:65"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .int (.var "n"),
      .gt (.var "n") (.int 0),
      .gt (.int (-1)) (.var "p"),
      .gt (.var "m") (.var "n"),
      .ne (.var "f") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "e") (.int 0)] }

/-- The regular source around `1` does not remove the zero resultant in the written result. -/
theorem rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then 2 else if s = "p" then -2 else if s = "a" then 2 else if s = "b" then 3 else if s = "c" then 1 else if s = "d" then 1 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansion] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]
  · have hs : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < v :=
      (show ContinuousAt (fun v : ℝ => v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hu : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < 1 + v :=
      (show ContinuousAt (fun v : ℝ => 1 + v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < 2 + 3 * v + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 2 + 3 * v + v ^ 2) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hs, hu, hq] with v hs hu hq
    real_defined [r, rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansion, env, Function.update, hs, hu, hq, hs.ne', hu.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `1` does not remove the zero resultant in the written result. -/
theorem rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then 2 else if s = "p" then -2 else if s = "a" then 2 else if s = "b" then 3 else if s = "c" then 1 else if s = "d" then 1 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansion] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansion, env]
  · have hs : ∀ᶠ v in 𝓝 (1 : ℂ), v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hu : ∀ᶠ v in 𝓝 (1 : ℂ), 1 + v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (1 : ℂ), 2 + 3 * v + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 2 + 3 * v + v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hs, hu, hq] with v hs hu hq
    complex_defined [r, rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansion, env, hs, hu, hq, Complex.slitPlane_ne_zero hs, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hq]
  · intro Φ
    complex_defined [r, rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansion, env]

/-- The written reduction with its original selectors. -/
def rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansion with
    id := rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:66"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .int (.var "n"),
      .gt (.var "n") (.int 0),
      .gt (.int (-1)) (.var "p"),
      .gt (.var "m") (.var "n"),
      .ne (.var "f") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "e") (.int 0)] }

/-- The regular source around `1` does not remove the zero resultant in the written result. -/
theorem rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then 2 else if s = "p" then -2 else if s = "a" then 4 else if s = "b" then 0 else if s = "c" then -1 else if s = "d" then 2 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansion] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]
  · have hs : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < v :=
      (show ContinuousAt (fun v : ℝ => v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hu : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < 2 + v :=
      (show ContinuousAt (fun v : ℝ => 2 + v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < 4 + -v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 4 + -v ^ 2) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hs, hu, hq] with v hs hu hq
    real_defined [r, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansion, env, Function.update, hs, hu, hq, hs.ne', hu.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `1` does not remove the zero resultant in the written result. -/
theorem rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then 2 else if s = "p" then -2 else if s = "a" then 4 else if s = "b" then 0 else if s = "c" then -1 else if s = "d" then 2 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansion] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansion, env]
  · have hs : ∀ᶠ v in 𝓝 (1 : ℂ), v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hu : ∀ᶠ v in 𝓝 (1 : ℂ), 2 + v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 2 + v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (1 : ℂ), 4 + -v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 4 + -v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hs, hu, hq] with v hs hu hq
    complex_defined [r, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansion, env, hs, hu, hq, Complex.slitPlane_ne_zero hs, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hq]
  · intro Φ
    complex_defined [r, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansion, env]

/-- The written reduction with its original selectors. -/
def rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansion with
    id := rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:67"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .int (.var "n"),
      .gt (.var "n") (.int 0),
      .gt (.int (-1)) (.var "p"),
      .gt (.var "m") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "e") (.int 0)] }

/-- The regular source around `1` does not remove the zero resultant in the written result. -/
theorem rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -2 else if s = "a" then 2 else if s = "b" then 3 else if s = "c" then 1 else if s = "d" then 1 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansion] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]
  · have hs : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < v :=
      (show ContinuousAt (fun v : ℝ => v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hu : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < 1 + v :=
      (show ContinuousAt (fun v : ℝ => 1 + v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < 2 + 3 * v + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 2 + 3 * v + v ^ 2) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hs, hu, hq] with v hs hu hq
    real_defined [r, rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansion, env, Function.update, hs, hu, hq, hs.ne', hu.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `1` does not remove the zero resultant in the written result. -/
theorem rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -2 else if s = "a" then 2 else if s = "b" then 3 else if s = "c" then 1 else if s = "d" then 1 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansion] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansion, env]
  · have hs : ∀ᶠ v in 𝓝 (1 : ℂ), v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hu : ∀ᶠ v in 𝓝 (1 : ℂ), 1 + v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (1 : ℂ), 2 + 3 * v + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 2 + 3 * v + v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hs, hu, hq] with v hs hu hq
    complex_defined [r, rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansion, env, hs, hu, hq, Complex.slitPlane_ne_zero hs, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hq]
  · intro Φ
    complex_defined [r, rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansion, env]

/-- The written reduction with its original selectors. -/
def rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansion with
    id := rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:72"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .int (.var "n"),
      .gt (.var "n") (.int 0),
      .gt (.int (-1)) (.var "p"),
      .gt (.var "m") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "e") (.int 0)] }

/-- The regular source around `1` does not remove the zero resultant in the written result. -/
theorem rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -2 else if s = "a" then 4 else if s = "b" then 0 else if s = "c" then -1 else if s = "d" then 2 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansion] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]
  · have hs : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < v :=
      (show ContinuousAt (fun v : ℝ => v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hu : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < 2 + v :=
      (show ContinuousAt (fun v : ℝ => 2 + v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hq : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < 4 + -v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 4 + -v ^ 2) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hs, hu, hq] with v hs hu hq
    real_defined [r, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansion, env, Function.update, hs, hu, hq, hs.ne', hu.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `1` does not remove the zero resultant in the written result. -/
theorem rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -2 else if s = "a" then 4 else if s = "b" then 0 else if s = "c" then -1 else if s = "d" then 2 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansion] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansion, env]
  · have hs : ∀ᶠ v in 𝓝 (1 : ℂ), v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hu : ∀ᶠ v in 𝓝 (1 : ℂ), 2 + v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 2 + v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hq : ∀ᶠ v in 𝓝 (1 : ℂ), 4 + -v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 4 + -v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hs, hu, hq] with v hs hu hq
    complex_defined [r, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansion, env, hs, hu, hq, Complex.slitPlane_ne_zero hs, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hq]
  · intro Φ
    complex_defined [r, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansion, env]

end OSR.Rubi
