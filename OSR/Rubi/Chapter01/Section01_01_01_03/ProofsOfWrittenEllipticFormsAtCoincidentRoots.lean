module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules039To052AndVersion4_16Rules036To046
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Coincident affine factors in the written reductions

The source is regular at `0`, although a written determinant is zero.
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

private theorem affine_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem affine_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

/-- The written rule under the original mathematical selectors. -/
def rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedForm with
    id := rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:49"
    conditions := [.gt (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 0),
      .gt (.app2 .mul (.var "f") (.pow (.var "b") (.int (-1)))) (.int 0),
      .ge (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "c"),
      .ge (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.pow (.var "b") (.int (-1)))) (.var "e"),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormAsPrinted.heads : List HeadSemantics := rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedForm.heads

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have h2 : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + 2 * v :=
      (show ContinuousAt (fun v : ℝ => 1 + 2 * v) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [affine_real, h2] with v hv h2
    real_defined [r, rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv, h2, h2.ne', Real.sqrt_pos.2 h2]
  · real_defined [r, rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
    (by simpa only [r, rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedForm, undefinedOnBranchCutsOf, undefinedAtZerosOf]
      using (h.2 E hE).2.2)
  · complex_defined [r, rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedForm, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, complex_sqrt_eq_zero]
  · have h2 : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + 2 * v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + 2 * v) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [affine_complex, h2] with v hv h2
    complex_defined [r, rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedForm, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff, hv, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero, h2, Complex.slitPlane_ne_zero h2]
  · complex_defined [r, rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedForm, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, complex_sqrt_eq_zero]

/-- The written rule under the original mathematical selectors. -/
def rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedForm with
    id := rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:44"
    conditions := [.gt (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 0),
      .gt (.app2 .mul (.var "f") (.pow (.var "b") (.int (-1)))) (.int 0),
      .ge (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "c"),
      .ge (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.pow (.var "b") (.int (-1)))) (.var "e"),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormAsPrinted.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedForm.heads

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have h2 : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + 2 * v :=
      (show ContinuousAt (fun v : ℝ => 1 + 2 * v) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [affine_real, h2] with v hv h2
    real_defined [r, rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv, h2, h2.ne', Real.sqrt_pos.2 h2]
  · real_defined [r, rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedForm, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `0` the source is regular but the written result has a zero affine divisor. -/
theorem rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
    (by simpa only [r, rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedForm, undefinedOnBranchCutsOf, undefinedAtZerosOf]
      using (h.2 E hE).2.2)
  · complex_defined [r, rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedForm, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, complex_sqrt_eq_zero]
  · have h2 : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + 2 * v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + 2 * v) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [affine_complex, h2] with v hv h2
    complex_defined [r, rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedForm, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff, hv, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero, h2, Complex.slitPlane_ne_zero h2]
  · complex_defined [r, rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedForm, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, complex_sqrt_eq_zero]

end OSR.Rubi
