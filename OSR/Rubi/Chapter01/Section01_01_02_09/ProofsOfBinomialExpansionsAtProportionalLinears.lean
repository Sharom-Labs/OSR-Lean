module

public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules066To090WithPowersOfLinearAndQuadraticBinomial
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

private theorem base_1_real : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => 1 + v ^ 2) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_1_complex : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + v ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + v ^ 2) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

/-- The written expression under its original selectors. -/
def rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion with
    id := rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:156"
    conditions := [.rat (.var "p"),
      .nint (.var "p"),
      .gt (.var "p") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0)] }

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then (1 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    refine ⟨⟨(1 / 2 : ℚ), by norm_num⟩, ?_⟩
    intro z hz
    have hodd : (2 * z : ℤ) = 1 := by
      exact_mod_cast (show (2 : ℝ) * (z : ℝ) = 1 by linear_combination -2 * hz)
    omega
  · filter_upwards [base_0_real, base_1_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then (1 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, intValue?_eq_some_iff]
    refine ⟨⟨(1 / 2 : ℚ), by norm_num⟩, ?_⟩
    intro z hz
    have hodd : (2 * z : ℤ) = 1 := by
      exact_mod_cast (show (2 : ℂ) * (z : ℂ) = 1 by linear_combination -2 * hz)
    omega
  · filter_upwards [base_0_complex, base_1_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, intValue?_eq_some_iff]

/-- The written expression under its original selectors. -/
def rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion with
    id := rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:174"
    conditions := [.nint (.var "n"),
      .nint (.var "p"),
      .gt (.var "p") (.int 0),
      .gt (.int (-1)) (.var "n"),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "e") (.int 0)] }

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then (1 / 2) else if s = "n" then (-3 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    constructor
    · intro z hz
      have hodd : (2 * z : ℤ) = -3 := by
        exact_mod_cast (show (2 : ℝ) * (z : ℝ) = -3 by linear_combination -2 * hz)
      omega
    · intro z hz
      have hodd : (2 * z : ℤ) = 1 := by
        exact_mod_cast (show (2 : ℝ) * (z : ℝ) = 1 by linear_combination -2 * hz)
      omega
  · filter_upwards [base_0_real, base_1_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The source is regular at `0`, but the written result has a zero divisor. -/
theorem rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then (1 / 2) else if s = "n" then (-3 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, intValue?_eq_some_iff]
    constructor
    · intro z hz
      have hodd : (2 * z : ℤ) = -3 := by
        exact_mod_cast (show (2 : ℂ) * (z : ℂ) = -3 by linear_combination -2 * hz)
      omega
    · intro z hz
      have hodd : (2 * z : ℤ) = 1 := by
        exact_mod_cast (show (2 : ℂ) * (z : ℂ) = 1 by linear_combination -2 * hz)
      omega
  · filter_upwards [base_0_complex, base_1_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, intValue?_eq_some_iff]

open OSR.Toolkit.BinomialOrderSplitting

/-- The displayed result with the release selectors, without inferred pattern nonzero tests. -/
def rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors : CalculusRule :=
  { rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted with
    id := rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted.id ++ "OnWrittenSelectors"
    conditions := rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted.conditions.take 3 }

/-- The source is defined near zero under the release tests, but the written result divides by zero. -/
theorem rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "p" then (1 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    refine ⟨⟨(1 / 2 : ℚ), by norm_num⟩, ?_⟩
    intro z hz
    have hodd : (2 * z : ℤ) = 1 := by
      exact_mod_cast (show (2 : ℝ) * (z : ℝ) = 1 by linear_combination -2 * hz)
    omega
  · filter_upwards [base_0_real, base_1_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The regular complex source at zero still gives a zero divisor in the written result. -/
theorem rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors_not_holds_complex :
    ¬ rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "p" then (1 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, intValue?_eq_some_iff]
    refine ⟨⟨(1 / 2 : ℚ), by norm_num⟩, ?_⟩
    intro z hz
    have hodd : (2 * z : ℤ) = 1 := by
      exact_mod_cast (show (2 : ℂ) * (z : ℂ) = 1 by linear_combination -2 * hz)
    omega
  · filter_upwards [base_0_complex, base_1_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, intValue?_eq_some_iff]

/-- Lower one order instead of dividing by the affine determinant. -/
def rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors (.left .factor (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.int (-1)))) "a" "c" (.pow (.var "x") (.int 2)) (.var "p")

def rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

def rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors.heads : List HeadSemantics := []

/-- The determinant-free reduction covers the full written source. -/
theorem rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors.heads [rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  let r := rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors
  let E : HeadInterpretation ℝ := .none
  let env : String → ℝ := fun s => if s = "p" then (1 / 2) else 1
  refine ⟨by simp, ?_, ⟨E, env, 0, ?_, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp [HeadInterpretation.Admits, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors.heads]
  · simp only [CoverageReading.real]
    real_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, E]
    refine ⟨⟨(1 / 2 : ℚ), by norm_num⟩, ?_⟩
    intro z hz
    have hodd : (2 * z : ℤ) = 1 := by
      exact_mod_cast (show (2 : ℝ) * (z : ℝ) = 1 by linear_combination -2 * hz)
    omega
  · simp only [CoverageReading.real]
    filter_upwards [base_0_real, base_1_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, E, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

theorem rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The determinant-free reduction covers the full written source. -/
theorem rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors.heads [rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting] .complex := by
  let r := rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors
  let E : HeadInterpretation ℂ := .none
  let env : String → ℂ := fun s => if s = "p" then (1 / 2) else 1
  refine ⟨by simp, ?_, ⟨E, env, 0, ?_, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp [HeadInterpretation.Admits, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors.heads]
  · simp only [CoverageReading.complex]
    complex_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, intValue?_eq_some_iff, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, E]
    refine ⟨⟨(1 / 2 : ℚ), by norm_num⟩, ?_⟩
    intro z hz
    have hodd : (2 * z : ℤ) = 1 := by
      exact_mod_cast (show (2 : ℂ) * (z : ℂ) = 1 by linear_combination -2 * hz)
    omega
  · simp only [CoverageReading.complex]
    filter_upwards [base_0_complex, base_1_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansionAsPrinted, rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, env, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- The displayed result with the release selectors, without inferred pattern nonzero tests. -/
def rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors : CalculusRule :=
  { rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted with
    id := rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted.id ++ "OnWrittenSelectors"
    conditions := rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted.conditions.take 4 }

/-- The source is defined near zero under the release tests, but the written result divides by zero. -/
theorem rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "p" then (1 / 2) else if s = "n" then (-3 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    constructor
    · intro z hz
      have hodd : (2 * z : ℤ) = -3 := by
        exact_mod_cast (show (2 : ℝ) * (z : ℝ) = -3 by linear_combination -2 * hz)
      omega
    · intro z hz
      have hodd : (2 * z : ℤ) = 1 := by
        exact_mod_cast (show (2 : ℝ) * (z : ℝ) = 1 by linear_combination -2 * hz)
      omega
  · filter_upwards [base_0_real, base_1_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The regular complex source at zero still gives a zero divisor in the written result. -/
theorem rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors_not_holds_complex :
    ¬ rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "p" then (1 / 2) else if s = "n" then (-3 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, intValue?_eq_some_iff]
    constructor
    · intro z hz
      have hodd : (2 * z : ℤ) = -3 := by
        exact_mod_cast (show (2 : ℂ) * (z : ℂ) = -3 by linear_combination -2 * hz)
      omega
    · intro z hz
      have hodd : (2 * z : ℤ) = 1 := by
        exact_mod_cast (show (2 : ℂ) * (z : ℂ) = 1 by linear_combination -2 * hz)
      omega
  · filter_upwards [base_0_complex, base_1_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, intValue?_eq_some_iff, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, intValue?_eq_some_iff]

open OSR.Toolkit.BinomialOrderSplitting

/-- Lower one order instead of dividing by the affine determinant. -/
def rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors (.left (.left .factor (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))) "f" "g" (.var "x") (.var "n")

def rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

def rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors.heads : List HeadSemantics := []

/-- The determinant-free reduction covers the full written source. -/
theorem rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors.heads [rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  let r := rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors
  let E : HeadInterpretation ℝ := .none
  let env : String → ℝ := fun s => if s = "p" then (1 / 2) else if s = "n" then (-3 / 2) else 1
  refine ⟨by simp, ?_, ⟨E, env, 0, ?_, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp [HeadInterpretation.Admits, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors.heads]
  · simp only [CoverageReading.real]
    real_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, E]
    constructor
    · intro z hz
      have hodd : (2 * z : ℤ) = -3 := by
        exact_mod_cast (show (2 : ℝ) * (z : ℝ) = -3 by linear_combination -2 * hz)
      omega
    · intro z hz
      have hodd : (2 * z : ℤ) = 1 := by
        exact_mod_cast (show (2 : ℝ) * (z : ℝ) = 1 by linear_combination -2 * hz)
      omega
  · simp only [CoverageReading.real]
    filter_upwards [base_0_real, base_1_real] with v hL hQ
    real_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, E, Function.update, hL, hL.ne', hQ, hQ.ne', (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne', mul_comm v]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

theorem rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The determinant-free reduction covers the full written source. -/
theorem rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors.heads [rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectorsByBinomialOrderSplitting] .complex := by
  let r := rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors
  let E : HeadInterpretation ℂ := .none
  let env : String → ℂ := fun s => if s = "p" then (1 / 2) else if s = "n" then (-3 / 2) else 1
  refine ⟨by simp, ?_, ⟨E, env, 0, ?_, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp [HeadInterpretation.Admits, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors.heads]
  · simp only [CoverageReading.complex]
    complex_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, intValue?_eq_some_iff, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, E]
    constructor
    · intro z hz
      have hodd : (2 * z : ℤ) = -3 := by
        exact_mod_cast (show (2 : ℂ) * (z : ℂ) = -3 by linear_combination -2 * hz)
      omega
    · intro z hz
      have hodd : (2 * z : ℤ) = 1 := by
        exact_mod_cast (show (2 : ℂ) * (z : ℂ) = 1 by linear_combination -2 * hz)
      omega
  · simp only [CoverageReading.complex]
    filter_upwards [base_0_complex, base_1_complex] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansionAsPrinted, rubi01_01_02_09Rule108LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, env, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hL, Complex.slitPlane_ne_zero hL, hQ, Complex.slitPlane_ne_zero hQ, principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hL), principal_sqrt_ne_zero (Complex.slitPlane_ne_zero hQ), mul_comm v]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

end OSR.Rubi
