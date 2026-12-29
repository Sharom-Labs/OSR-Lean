module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules093To118WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# The written reductions at proportional affine factors

Both affine factors are `1 + x`, and the quadratic is `1 + 3 x + 2 x²`.
The determinant of the affine factors is zero, but the source is regular near `0`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem sample_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + 3 * v + 2 * v ^ 2 := by
  have h : ContinuousAt (fun v : ℝ => 1 + 3 * v + 2 * v ^ 2) 0 := by fun_prop
  exact h.eventually (lt_mem_nhds (by norm_num))

private theorem sample_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + 3 * v + 2 * v ^ 2 ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun v : ℂ => 1 + 3 * v + 2 * v ^ 2) 0 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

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

private theorem odd_half_ne_int {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {v : 𝕜} (a : ℤ)
    (ha : ¬ (2 : ℤ) ∣ a) (hv : v * ((2 : ℤ) : 𝕜) = (a : 𝕜)) (k : ℤ) : v ≠ k :=
  fun h => InterpretationLaws.not_exists_int_and_of_not_dvd (𝕜 := 𝕜) (Q := fun _ => True)
    a 2 ha hv ⟨k, h, trivial⟩

/-- The written reduction with its original selectors. -/
def rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion with
    id := rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:155"
    conditions := [.rat (.var "p"),
      .nint (.var "p"),
      .gt (.var "p") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0)] }

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then 1 / 2 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsPrinted, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsPrinted, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, env, FieldInterpretation.real, PowerExtension.real]
    exact ⟨⟨(1 / 2 : ℚ), by norm_num⟩, fun k hk => odd_half_ne_int 1 (by decide) (by norm_num) k ((intValue?_eq_some_iff _ _).1 hk)⟩
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsPrinted, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsPrinted, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then 1 / 2 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsPrinted, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsPrinted, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, env]
    exact ⟨⟨(1 / 2 : ℚ), by norm_num⟩, odd_half_ne_int 1 (by decide) (by norm_num)⟩
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsPrinted, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsPrinted, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, env]

/-- The written reduction with its original selectors. -/
def rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction with
    id := rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:160"
    excluded := []
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
      .gt (.int (-1)) (.var "m"),
      .ne (.var "e") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "g") (.int 0)] }

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsPrinted, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsPrinted, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsPrinted, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsPrinted, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsPrinted, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsPrinted, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsPrinted, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl, complex_sqrt_eq_zero]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAsPrinted, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, env]

/-- The written reduction with its original selectors. -/
def rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion with
    id := rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:166"
    conditions := [.ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsPrinted, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsPrinted, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsPrinted, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsPrinted, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsPrinted, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsPrinted, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsPrinted, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl, complex_sqrt_eq_zero]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsPrinted, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, env]

/-- The written reduction with its original selectors. -/
def rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion with
    id := rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:171"
    conditions := [.nint (.var "n"),
      .nint (.var "p"),
      .gt (.var "p") (.int 0),
      .gt (.int (-1)) (.var "n"),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "e") (.int 0)] }

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then 1 / 2 else if s = "n" then -(3 / 2) else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsPrinted, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsPrinted, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real]
    exact ⟨fun k hk => odd_half_ne_int (-3) (by decide) (by norm_num) k ((intValue?_eq_some_iff _ _).1 hk), fun k hk => odd_half_ne_int 1 (by decide) (by norm_num) k ((intValue?_eq_some_iff _ _).1 hk)⟩
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsPrinted, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsPrinted, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then 1 / 2 else if s = "n" then -(3 / 2) else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsPrinted, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsPrinted, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, env]
    exact ⟨odd_half_ne_int (-3) (by decide) (by norm_num), odd_half_ne_int 1 (by decide) (by norm_num)⟩
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsPrinted, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsPrinted, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, env]

section
noncomputable section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-!
## The repeated affine pole in rule 104

Write `U = d + e x`, `V = f + g x`, `Q = a + b x + c x²`, and
`H = 1/(√U √V √Q)`. On the proportional locus, `g U = e V`, so
`H' = -e H/U - H Q'/(2 Q)`. This gives the recurrence without dividing by
the affine determinant or combining square roots across branch cuts.
-/

/-- Integrate by parts using the reciprocal of the three square roots. -/
def rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors : CalculusRule :=
  {rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion with
    id := rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion.id ++ "AtProportionalFactors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:166"
    result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int (-1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.int (2)) (.var "e")) (.int (-1)))) (.var "I1")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (-1)))))]
    conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f"))) (.int 0), .ne (.var "e") (.int 0)] }

private theorem rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors.conditions rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors.body rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors.result rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors,
    rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion,
    AllConditionsHold,
    ConditionHolds,
    AllIntegrandsDefined,
    TermIsDefined,
    exprValue,
    assignmentWithIntegrals,
    Expr.closed,
    String.reduceEq,
    ne_eq,
    not_false_eq_true,
    Function.update_of_ne,
    Function.update_self,
    ite_true,
    ite_false,
    true_and,
    and_true,
    Bool.and_true,
    Int.reduceNeg,
    Int.reduceLT,
    forall_const,
    zpow_neg,
    zpow_ofNat,
    pow_one,
    Int.cast_neg,
    Int.cast_one,
    Int.cast_ofNat,
    Int.cast_zero,
    IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨⟨H2, H3⟩, H4⟩, H5⟩ := hF
  replace H2 := H2.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H2 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + e * x) (e := 3 * 2⁻¹) (r := I.root (d + e * x) 2 * (d + e * x)) 1 H2
      (by push_cast; ring) (by simp only [zpow_ofNat,
    pow_one])
  simp only [hp1.2] at H5 ⊢
  have hu := L.pow.ne_zero _ _ H2
  have htRoot : I.root (f + g * x) 2 ≠ 0 := fun h => H5 (by rw [h]; ring)
  have hqRoot : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := fun h => H5 (by rw [h]; ring)
  have ht : f + g * x ≠ 0 := fun h => (pow_ne_zero 2 htRoot) ((L.root_sq _ H3).trans h)
  have hq : a + b * x + c * x ^ 2 ≠ 0 := fun h => (pow_ne_zero 2 hqRoot) ((L.root_sq _ H4).trans h)
  have hdom := And.intro (And.intro (And.intro hr1 H3) H4)
    (mul_ne_zero (mul_ne_zero (L.root_ne_zero hr1 hu) htRoot) hqRoot)
  have he := hc.2
  refine ⟨⟨hdom, hq⟩, ⟨⟨⟨he, hdom⟩, mul_ne_zero two_ne_zero he⟩,
    ⟨⟨fun _ => hu, fun _ => ht⟩, fun _ => hq⟩⟩, ?_⟩
  have hprop : g * (d + e * x) - e * (f + g * x) = 0 := by linear_combination hc.1
  generalize I.root (d + e * x) 2 = U, I.root (f + g * x) 2 = V, I.root (a + b * x + c * x ^ 2) 2 = W at *
  have hU : U ≠ 0 := fun h => hdom.2 (by simp [h])
  have hV : V ≠ 0 := fun h => hdom.2 (by simp [h])
  have hW : W ≠ 0 := fun h => hdom.2 (by simp [h])
  generalize d + e * x = u, f + g * x = t, a + b * x + c * x ^ 2 = q at *
  field_simp
  linear_combination q * hprop

theorem rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors_holds_real :
    rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors_holds_complex :
    rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors_holds_of_laws InterpretationLaws.complex

end
end

end OSR.Rubi
