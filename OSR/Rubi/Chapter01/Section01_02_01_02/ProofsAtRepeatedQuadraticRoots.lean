module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules001To022WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules044To076WithPowersOfLinearAndQuadratic
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# The printed reductions at a repeated root of the quadratic

At the sample quadratic `1 + 2 x + x²`, the integrand is regular near `0`.
The written denominator vanishes, even though the source is regular.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem sample_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + 2 * v + v ^ 2 := by
  have h : ContinuousAt (fun v : ℝ => 1 + 2 * v + v ^ 2) 0 := by fun_prop
  exact h.eventually (lt_mem_nhds (by norm_num))

private theorem sample_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 0 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, one_div, complex_sqrt_eq_zero, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem scale_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem scale_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

/-- Keep the release conditions and the unchanged result. -/
def rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:15"
    conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
      .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .ge (.int 1) (.var "m"),
      .rat (.var "m"),
      .int (.app2 .mul (.int 2) (.var "p")),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The repeated root makes the written result undefined over `ℝ`. -/
theorem rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -3 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · filter_upwards [sample_real, scale_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, List.head!]

/-- The repeated root makes the written result undefined over `ℂ`. -/
theorem rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -3 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, env]
    exact ⟨1, by norm_num⟩
  · filter_upwards [sample_complex, scale_complex] with v hv hl
    have hn := Complex.slitPlane_ne_zero hv
    have hln := Complex.slitPlane_ne_zero hl
    complex_defined [r, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, env, hv, hl, hn, hln]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, env]

/-- Keep the release conditions and the unchanged result. -/
def rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted : CalculusRule :=
  { rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution with
    id := rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:62"
    conditions := [.ne (.var "e") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The repeated root makes the written residual undefined over `ℝ`. -/
theorem rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl  env 0 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, scale_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution, env, Function.update, hv, hl, hv.ne', hl.ne', (Real.sqrt_pos.2 hv), (mul_pos hl (Real.sqrt_pos.2 hv)).ne']
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution, env, FieldInterpretation.real, PowerExtension.real, List.head!]

/-- The repeated root makes the written residual undefined over `ℂ`. -/
theorem rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl  env 0 ?_ ?_ (r.integrals.head!) ?_ ?_
  · complex_defined [r, rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution, env]
  · filter_upwards [sample_complex, scale_complex] with v hv hl
    have hn := Complex.slitPlane_ne_zero hv
    have hln := Complex.slitPlane_ne_zero hl
    have hs := (complex_sqrt_eq_zero _).not.mpr hn
    complex_defined [r, rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution, env, hv, hl, hn, hln, hs, mul_ne_zero hln hs]
  · exact List.mem_cons_self ..
  · complex_defined [r, rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution, env]

/-- Keep the release conditions and the unchanged result. -/
def rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:61"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The repeated root makes the written result undefined over `ℝ`. -/
theorem rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "m" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, scale_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, List.head!]

/-- The repeated root makes the written result undefined over `ℂ`. -/
theorem rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "m" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, scale_complex] with v hv hl
    have hn := Complex.slitPlane_ne_zero hv
    have hln := Complex.slitPlane_ne_zero hl
    complex_defined [r, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, env, hv, hl, hn, hln]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule061LinearPowerTimesQuadraticPowerReduction, env]

/-- Keep the release conditions and the unchanged result. -/
def rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:64"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The repeated root makes the written result undefined over `ℝ`. -/
theorem rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, scale_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, List.head!]

/-- The repeated root makes the written result undefined over `ℂ`. -/
theorem rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, scale_complex] with v hv hl
    have hn := Complex.slitPlane_ne_zero hv
    have hln := Complex.slitPlane_ne_zero hl
    complex_defined [r, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, env, hv, hl, hn, hln]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule064LinearPowerTimesQuadraticPowerReduction, env]

/-- Keep the release conditions and the unchanged result. -/
def rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedForm with
    id := rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:66"
    conditions := [.ne (.var "e") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The repeated root makes the written result undefined over `ℝ`. -/
theorem rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl  env 0 ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted, rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedForm, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, scale_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted, rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedForm, env, Function.update, hv, hl, hv.ne', hl.ne']
  · real_defined [r, rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted, rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedForm, env, FieldInterpretation.real, PowerExtension.real, List.head!]

/-- The repeated root makes the written result undefined over `ℂ`. -/
theorem rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl  env 0 ?_ ?_ ?_
  · complex_defined [r, rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted, rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedForm, env]
  · filter_upwards [sample_complex, scale_complex] with v hv hl
    have hn := Complex.slitPlane_ne_zero hv
    have hln := Complex.slitPlane_ne_zero hl
    complex_defined [r, rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted, rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedForm, env, hv, hl, hn, hln]
  · complex_defined [r, rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedFormAsPrinted, rubi01_02_01_02Rule066LinearOverQuadraticToThreeHalvesClosedForm, env]

/-- Keep the release conditions and the unchanged result. -/
def rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_02Rule067LinearTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule067LinearTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:67"
    conditions := [.gt (.int (-1)) (.var "p"),
      .ne (.var "p") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
      .ne (.var "e") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The repeated root makes the written result undefined over `ℝ`. -/
theorem rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, scale_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, List.head!]

/-- The repeated root makes the written result undefined over `ℂ`. -/
theorem rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, scale_complex] with v hv hl
    have hn := Complex.slitPlane_ne_zero hv
    have hln := Complex.slitPlane_ne_zero hl
    complex_defined [r, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReduction, env, hv, hl, hn, hln]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule067LinearTimesQuadraticPowerReduction, env]

end OSR.Rubi
