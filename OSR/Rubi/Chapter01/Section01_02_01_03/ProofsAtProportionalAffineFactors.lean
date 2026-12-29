module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules093To118WithPowersOfLinear
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.LinearCombination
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

end OSR.Rubi
