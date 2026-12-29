module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules055To064OfXPowerAndBinomialPowerOverBinomialOrTrinomial
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.Algebraic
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

private theorem neg_three_halves_not_int {K : Type} [NontriviallyNormedField K] [CharZero K]
    (j : ℤ) : -(3 / 2 : K) ≠ j := fun h =>
  not_intCast_of_not_dvd (-3) 2 (by field_simp; norm_num) (by omega) ⟨j, h⟩

/-- The written reduction with its original selectors. -/
def rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansion with
    id := rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:51"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .int (.var "n"),
      .gt (.var "n") (.int 0),
      .nint (.var "q"),
      .gt (.int (-1)) (.var "q"),
      .gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))),
      .ne (.var "f") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The regular source around `1` does not remove the zero resultant in the written result. -/
theorem rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then 2 else if s = "q" then -(3 / 2) else if s = "a" then 2 else if s = "b" then 3 else if s = "c" then 1 else if s = "d" then 1 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansion] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]
    exact fun j h => neg_three_halves_not_int j ((intValue?_eq_some_iff _ _).mp h)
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
    real_defined [r, rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansion, env, Function.update, hs, hu, hq, hs.ne', hu.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `1` does not remove the zero resultant in the written result. -/
theorem rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then 2 else if s = "q" then -(3 / 2) else if s = "a" then 2 else if s = "b" then 3 else if s = "c" then 1 else if s = "d" then 1 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansion] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansion, env]
    exact neg_three_halves_not_int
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
    complex_defined [r, rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansion, env, hs, hu, hq, Complex.slitPlane_ne_zero hs, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hq]
  · intro Φ
    complex_defined [r, rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansion, env]

/-- The written reduction with its original selectors. -/
def rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansion with
    id := rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:52"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .int (.var "n"),
      .gt (.var "n") (.int 0),
      .nint (.var "q"),
      .gt (.int (-1)) (.var "q"),
      .gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))),
      .ne (.var "f") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The regular source around `1` does not remove the zero resultant in the written result. -/
theorem rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then 2 else if s = "q" then -(3 / 2) else if s = "a" then 4 else if s = "b" then 0 else if s = "c" then -1 else if s = "d" then 2 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansion] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]
    exact fun j h => neg_three_halves_not_int j ((intValue?_eq_some_iff _ _).mp h)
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
    real_defined [r, rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansion, env, Function.update, hs, hu, hq, hs.ne', hu.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `1` does not remove the zero resultant in the written result. -/
theorem rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then 2 else if s = "q" then -(3 / 2) else if s = "a" then 4 else if s = "b" then 0 else if s = "c" then -1 else if s = "d" then 2 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansion] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansion, env]
    exact neg_three_halves_not_int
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
    complex_defined [r, rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansion, env, hs, hu, hq, Complex.slitPlane_ne_zero hs, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hq]
  · intro Φ
    complex_defined [r, rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule056XPowerTimesBinomialPowerOverBinomialExpansion, env]

/-- The written reduction with its original selectors. -/
def rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansion with
    id := rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:53"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .int (.var "n"),
      .gt (.var "n") (.int 0),
      .nint (.var "q"),
      .gt (.int (-1)) (.var "q"),
      .gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
      .ge (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m"),
      .ne (.var "f") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The regular source around `1` does not remove the zero resultant in the written result. -/
theorem rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "q" then -(3 / 2) else if s = "a" then 2 else if s = "b" then 3 else if s = "c" then 1 else if s = "d" then 1 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansion] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]
    exact fun j h => neg_three_halves_not_int j ((intValue?_eq_some_iff _ _).mp h)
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
    real_defined [r, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansion, env, Function.update, hs, hu, hq, hs.ne', hu.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `1` does not remove the zero resultant in the written result. -/
theorem rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "q" then -(3 / 2) else if s = "a" then 2 else if s = "b" then 3 else if s = "c" then 1 else if s = "d" then 1 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansion] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansion, env]
    exact neg_three_halves_not_int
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
    complex_defined [r, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansion, env, hs, hu, hq, Complex.slitPlane_ne_zero hs, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hq]
  · intro Φ
    complex_defined [r, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansion, env]

/-- The written reduction with its original selectors. -/
def rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansion with
    id := rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:54"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .int (.var "n"),
      .gt (.var "n") (.int 0),
      .nint (.var "q"),
      .gt (.int (-1)) (.var "q"),
      .gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
      .ge (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m"),
      .ne (.var "f") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The regular source around `1` does not remove the zero resultant in the written result. -/
theorem rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "q" then -(3 / 2) else if s = "a" then 4 else if s = "b" then 0 else if s = "c" then -1 else if s = "d" then 2 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansion] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]
    exact fun j h => neg_three_halves_not_int j ((intValue?_eq_some_iff _ _).mp h)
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
    real_defined [r, rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansion, env, Function.update, hs, hu, hq, hs.ne', hu.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `1` does not remove the zero resultant in the written result. -/
theorem rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "q" then -(3 / 2) else if s = "a" then 4 else if s = "b" then 0 else if s = "c" then -1 else if s = "d" then 2 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansion] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansion, env]
    exact neg_three_halves_not_int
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
    complex_defined [r, rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansion, env, hs, hu, hq, Complex.slitPlane_ne_zero hs, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hq]
  · intro Φ
    complex_defined [r, rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule058XPowerTimesBinomialPowerOverBinomialExpansion, env]

end OSR.Rubi
