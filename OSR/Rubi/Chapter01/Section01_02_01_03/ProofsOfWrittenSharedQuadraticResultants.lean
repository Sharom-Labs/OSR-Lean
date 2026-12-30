module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules043To060WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules093To118WithPowersOfLinear
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Shared-root refutations under the release selectors

The factors `1 + x` and `1 + 3 x + 2 x²` share a root at `-1`.
The resultant in the written formula is zero, but the source is regular near `0`.
The source conditions below retain only the release selectors.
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

/-- Restore the release selectors without changing the result. -/
def rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  {rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction.id ++ "AsWritten"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:118"
    conditions := [.gt (.var "p") (.int 0),
      .gt (.int (-2)) (.var "m"),
      .gt (.int 0) (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))),
      .or (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0))] }

/-- At the regular source point, a shared root makes the resultant in the written result vanish. -/
theorem rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := fun s => if s = "m" then -5 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At the regular source point, a shared root makes the resultant in the written result vanish. -/
theorem rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := fun s => if s = "m" then -5 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction, env]

/-- Restore the release selectors without changing the result. -/
def rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  {rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction.id ++ "AsWritten"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:127"
    conditions := [.int (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)),
      .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)),
      .ne (.var "m") (.int (-1))] }

/-- At the regular source point, a shared root makes the resultant in the written result vanish. -/
theorem rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := fun s => if s = "m" then -6 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At the regular source point, a shared root makes the resultant in the written result vanish. -/
theorem rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := fun s => if s = "m" then -6 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction, env]

/-- Restore the release selectors without changing the result. -/
def rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten : CalculusRule :=
  {rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion with
    id := rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion.id ++ "AsWritten"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:172"
    conditions := [.nint (.var "n"),
      .nint (.var "p"),
      .gt (.int (-1)) (.var "p"),
      .gt (.var "n") (.int 0)] }

/-- At the regular source point, a shared root makes the resultant in the written result vanish. -/
theorem rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten
  let env : String → ℝ := fun s => if s = "p" then -(3 / 2) else if s = "n" then 1 / 2 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real]
    exact ⟨fun k h => odd_half_ne_int 1 (by decide) (by norm_num) k ((intValue?_eq_some_iff _ _).1 h),
      fun k h => odd_half_ne_int (-3) (by decide) (by norm_num) k ((intValue?_eq_some_iff _ _).1 h)⟩
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- At the regular source point, a shared root makes the resultant in the written result vanish. -/
theorem rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten
  let env : String → ℂ := fun s => if s = "p" then -(3 / 2) else if s = "n" then 1 / 2 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion, env]
    exact ⟨odd_half_ne_int 1 (by decide) (by norm_num), odd_half_ne_int (-3) (by decide) (by norm_num)⟩
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion, env]

end OSR.Rubi
