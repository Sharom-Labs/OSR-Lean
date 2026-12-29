module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules013To115
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules027To087
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules043To060WithPowersOfLinear
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Vanishing divisors in written reductions

The source stays regular on a neighborhood of the witness.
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

private theorem base_0_real : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + v :=
  (show ContinuousAt (fun v : ℝ => 1 + v) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_0_complex : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + v ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + v) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

private theorem base_1_real : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 2 + v :=
  (show ContinuousAt (fun v : ℝ => 2 + v) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_1_complex : ∀ᶠ v in 𝓝 (0 : ℂ), 2 + v ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 2 + v) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

private theorem base_2_real : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + 2 * v + v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => 1 + 2 * v + v ^ 2) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_2_complex : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

/-- The written formula and its original mathematical selectors. -/
def rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:46"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g"))))) (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real, base_1_real, base_2_real] with v h0 h1 h2
    real_defined [r, rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne', h2, h2.ne']
  · real_defined [r, rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real]

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · complex_defined [r, rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env]
  · filter_upwards [base_0_complex, base_1_complex, base_2_complex] with v h0 h1 h2
    complex_defined [r, rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1, h2, Complex.slitPlane_ne_zero h2]
  · complex_defined [r, rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env]

/-- The written formula and its original mathematical selectors. -/
def rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:131"
    conditions := [.int (.var "n"),
      .gt (.var "n") (.int 1),
      .int (.var "m"),
      .gt (.var "m") (.int 0),
      .gt (.int (-1)) (.var "p"),
      .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

noncomputable def rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads : List HeadSemantics := rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction.heads

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "n" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_ (h.2 E hE)
  · intro i hi
    simp [r, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [base_0_real, base_1_real, base_2_real] with v h0 h1 h2
    real_defined [r, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, h0, h0.ne', h1, h1.ne', h2, h2.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "n" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
    (by simpa only [r, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction, undefinedOnBranchCutsOf, undefinedAtZerosOf]
      using (h.2 E hE).2.2)
  · intro i hi
    simp [r, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [base_0_complex, base_1_complex, base_2_complex] with v h0 h1 h2
    complex_defined [r, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1, h2, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- The written formula and its original mathematical selectors. -/
def rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:148"
    conditions := [.int (.var "n"),
      .gt (.var "n") (.int 1),
      .gt (.int (-1)) (.var "p"),
      .gt (.var "m") (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

noncomputable def rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads : List HeadSemantics := rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction.heads

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "n" then 2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_ (h.2 E hE)
  · intro i hi
    simp [r, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [base_0_real, base_1_real, base_2_real] with v h0 h1 h2
    real_defined [r, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, h0, h0.ne', h1, h1.ne', h2, h2.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "n" then 2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
    (by simpa only [r, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction, undefinedOnBranchCutsOf, undefinedAtZerosOf]
      using (h.2 E hE).2.2)
  · intro i hi
    simp [r, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [base_0_complex, base_1_complex, base_2_complex] with v h0 h1 h2
    complex_defined [r, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1, h2, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- The written formula and its original mathematical selectors. -/
def rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:149"
    conditions := [.int (.var "n"),
      .gt (.var "n") (.int 1),
      .gt (.int (-1)) (.var "p"),
      .int (.var "m"),
      .gt (.int 0) (.var "m"),
      .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

noncomputable def rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads : List HeadSemantics := rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction.heads

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "n" then 2 else if s = "d" then 2 else if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_ (h.2 E hE)
  · intro i hi
    simp [r, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [base_0_real, base_1_real, base_2_real] with v h0 h1 h2
    real_defined [r, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, h0, h0.ne', h1, h1.ne', h2, h2.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "n" then 2 else if s = "d" then 2 else if s = "m" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
    (by simpa only [r, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction, undefinedOnBranchCutsOf, undefinedAtZerosOf]
      using (h.2 E hE).2.2)
  · intro i hi
    simp [r, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [base_0_complex, base_1_complex, base_2_complex] with v h0 h1 h2
    complex_defined [r, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1, h2, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- The written formula and its original mathematical selectors. -/
def rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:150"
    conditions := [.int (.var "n"),
      .gt (.var "n") (.int 1),
      .gt (.int (-1)) (.var "p"),
      .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

noncomputable def rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads : List HeadSemantics := rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction.heads

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "n" then 2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_ (h.2 E hE)
  · intro i hi
    simp [r, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [base_0_real, base_1_real, base_2_real] with v h0 h1 h2
    real_defined [r, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, h0, h0.ne', h1, h1.ne', h2, h2.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `0` the source is regular but the written result divides by zero. -/
theorem rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "n" then 2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
    (by simpa only [r, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction, undefinedOnBranchCutsOf, undefinedAtZerosOf]
      using (h.2 E hE).2.2)
  · intro i hi
    simp [r, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [base_0_complex, base_1_complex, base_2_complex] with v h0 h1 h2
    complex_defined [r, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1, h2, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

end OSR.Rubi
