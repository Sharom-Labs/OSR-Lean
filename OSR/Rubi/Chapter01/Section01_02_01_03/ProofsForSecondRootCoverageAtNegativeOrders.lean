module

public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsAtConstantFirstAffinePower
public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsAtTwoAffineRoots
public import OSR.Toolkit.CenteredQuadraticPrimitive
public import OSR.Toolkit.StationaryAffineProducts
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Written divisions at zero first slope

The witnesses satisfy the release selectors. The source is regular around zero, but the displayed divisor vanishes.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit OSR.Toolkit.CenteredPowerPrimitive Filter Topology
open OSR.Toolkit.StationaryAffineProducts (secondConstant secondSlopeZero pull_second_affine_power)

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, Complex.div_re, Complex.div_im, Complex.normSq_apply, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem affine_chart_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem affine_chart_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, List.forall_mem_cons, List.not_mem_nil, intValue?_eq_some_iff, Function.update] $loc)


/-- The literal release tests, without nonzero guards added for the affine pattern. -/
def rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  { rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .eq (.app2 .add (.var "m") (.var "p")) (.int 0),
      .gt (.int (-1)) (.var "n"),
      .int (.app2 .mul (.int 2) (.var "p"))] }

/-- The written divisor vanishes here even though every source base is one at the witness. -/
theorem rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then -(1 / 2)
    else if s = "n" then -2 else if s = "p" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_chart_real] with v hv
    real_defined [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, hv, hv.ne', (Real.sqrt_pos.2 hv).ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The written divisor vanishes here even though every source base is one at the witness. -/
theorem rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then -(1 / 2)
    else if s = "n" then -2 else if s = "p" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env, Complex.cpow_natCast]
  · filter_upwards [affine_chart_complex] with v hv
    complex_defined [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env, Complex.cpow_natCast, hv, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env, Complex.cpow_natCast]

/-- A stationary second affine power leaves the affine–quadratic source as the residual. -/
def rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower : CalculusRule :=
  { rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower"
    shape := .antiderivRec
    result := mul secondConstant (v "I1")
    integrals := [("I1", mul (.pow affine m) (.pow quad p))]
    conditions := [secondSlopeZero] }

theorem rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower_holds_real :
    rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower.HoldsForAllExponents .real := .of_off_all_cuts_real (pull_second_affine_power InterpretationLaws.real)

/-- The stationary, common-root and ordinary charts apply on the written source. -/
theorem rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction] .real := by
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then -(1 / 2)
    else if s = "n" then -2 else if s = "p" then 1 / 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, env] at ⊢
  · filter_upwards [affine_chart_real] with v hv
    read_chart [rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env, hv, hv.ne', (Real.sqrt_pos.2 hv).ne'] at ⊢
  · intro EI _ env t ht
    have hw := ht.1
    read_chart [rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, Int.cast_neg] at hw
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower, he] at ⊢
    by_cases hg : env "g" = 0
    · refine ⟨rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower, secondSlopeZero, hg] at ⊢
    obtain ⟨hr, hs, hx⟩ := hw
    by_cases hd : env "b" * env "e" * env "g" + -(env "c" * env "d" * env "g") + -(env "c" * env "e" * env "f") = 0
    · refine ⟨rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots, Int.cast_neg, hr, hs, hx, he, hg, hd] at ⊢
    · have hz : env "n" + 1 ≠ 0 := by
        intro h
        have h' : env "n" = -1 := by linear_combination h
        have hlt := hx.1
        simp [h'] at hlt
      refine ⟨rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, Int.cast_neg, hr, hs, he, hg, hd, hz] at ⊢

theorem rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower_holds_complex :
    rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (pull_second_affine_power InterpretationLaws.complex)

/-- The stationary, common-root and ordinary charts apply on the written source. -/
theorem rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction] .complex := by
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then -(1 / 2)
    else if s = "n" then -2 else if s = "p" then 1 / 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, env] at ⊢
  · filter_upwards [affine_chart_complex] with v hv
    read_chart [rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, env, hv, Complex.slitPlane_ne_zero hv] at ⊢
  · intro EI _ env t ht
    have hw := ht.1
    read_chart [rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAsWritten, Int.cast_neg] at hw
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower, he] at ⊢
    by_cases hg : env "g" = 0
    · refine ⟨rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower, secondSlopeZero, hg] at ⊢
    obtain ⟨hr, hs, hx⟩ := hw
    by_cases hd : env "b" * env "e" * env "g" + -(env "c" * env "d" * env "g") + -(env "c" * env "e" * env "f") = 0
    · refine ⟨rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots, Int.cast_neg, hr, hs, hx, he, hg, hd] at ⊢
    · have hz : env "n" + 1 ≠ 0 := by
        intro h
        have h' : env "n" = -1 := by linear_combination h
        have hlt := hx.1
        simp [h'] at hlt
      refine ⟨rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule076TwoLinearPowersTimesQuadraticPowerReduction, Int.cast_neg, hr, hs, he, hg, hd, hz] at ⊢

/-- The literal release tests, without nonzero guards added for the affine pattern. -/
def rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  { rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
      .gt (.int (-1)) (.var "n"),
      .int (.app2 .mul (.int 2) (.var "p"))] }

/-- The written divisor vanishes here even though every source base is one at the witness. -/
theorem rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 1 / 2
    else if s = "n" then -2 else if s = "p" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_chart_real] with v hv
    real_defined [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, hv, hv.ne', (Real.sqrt_pos.2 hv).ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The written divisor vanishes here even though every source base is one at the witness. -/
theorem rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 1 / 2
    else if s = "n" then -2 else if s = "p" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env, Complex.cpow_natCast]
  · filter_upwards [affine_chart_complex] with v hv
    complex_defined [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env, Complex.cpow_natCast, hv, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env, Complex.cpow_natCast]

/-- A stationary second affine power leaves the affine–quadratic source as the residual. -/
def rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower : CalculusRule :=
  { rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower"
    shape := .antiderivRec
    result := mul secondConstant (v "I1")
    integrals := [("I1", mul (.pow affine m) (.pow quad p))]
    conditions := [secondSlopeZero] }

theorem rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower_holds_real :
    rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower.HoldsForAllExponents .real := .of_off_all_cuts_real (pull_second_affine_power InterpretationLaws.real)

/-- The stationary, common-root and ordinary charts apply on the written source. -/
theorem rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction] .real := by
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 1 / 2
    else if s = "n" then -2 else if s = "p" then 1 / 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, env] at ⊢
  · filter_upwards [affine_chart_real] with v hv
    read_chart [rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env, hv, hv.ne', (Real.sqrt_pos.2 hv).ne'] at ⊢
  · intro EI _ env t ht
    have hw := ht.1
    read_chart [rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, Int.cast_neg] at hw
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower, he] at ⊢
    by_cases hg : env "g" = 0
    · refine ⟨rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower, secondSlopeZero, hg] at ⊢
    obtain ⟨hr, hs, hx⟩ := hw
    by_cases hd : env "b" * env "e" * env "g" + -(env "c" * env "d" * env "g") + -(env "c" * env "e" * env "f") = 0
    · refine ⟨rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots, Int.cast_neg, hr, hs, hx, he, hg, hd] at ⊢
      intro h
      have hc : (2 : ℝ) = 0 := by linear_combination h - hs
      norm_num at hc
    · have hz : env "n" + 1 ≠ 0 := by
        intro h
        have h' : env "n" = -1 := by linear_combination h
        have hlt := hx.1
        simp [h'] at hlt
      refine ⟨rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, Int.cast_neg, hr, hs, he, hg, hd, hz] at ⊢

theorem rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower_holds_complex :
    rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (pull_second_affine_power InterpretationLaws.complex)

/-- The stationary, common-root and ordinary charts apply on the written source. -/
theorem rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction] .complex := by
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 1 / 2
    else if s = "n" then -2 else if s = "p" then 1 / 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, env] at ⊢
  · filter_upwards [affine_chart_complex] with v hv
    read_chart [rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, env, hv, Complex.slitPlane_ne_zero hv] at ⊢
  · intro EI _ env t ht
    have hw := ht.1
    read_chart [rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAsWritten, Int.cast_neg] at hw
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantAffinePower, he] at ⊢
    by_cases hg : env "g" = 0
    · refine ⟨rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtConstantSecondAffinePower, secondSlopeZero, hg] at ⊢
    obtain ⟨hr, hs, hx⟩ := hw
    by_cases hd : env "b" * env "e" * env "g" + -(env "c" * env "d" * env "g") + -(env "c" * env "e" * env "f") = 0
    · refine ⟨rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots, Int.cast_neg, hr, hs, hx, he, hg, hd] at ⊢
      intro h
      have hc : (2 : ℂ) = 0 := by linear_combination h - hs
      norm_num at hc
    · have hz : env "n" + 1 ≠ 0 := by
        intro h
        have h' : env "n" = -1 := by linear_combination h
        have hlt := hx.1
        simp [h'] at hlt
      refine ⟨rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule079TwoLinearPowersTimesQuadraticPowerReduction, Int.cast_neg, hr, hs, he, hg, hd, hz] at ⊢

end OSR.Rubi
