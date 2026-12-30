module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules023To040WithPowersOfQuadratic
public import OSR.Toolkit.ReductionFormula
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- With zero affine slope, the entire powered factor can leave the integral.
Its definedness comes from the unchanged source, not a new guard on the intercept. -/
theorem InterpretationLaws.reduction_holds_pull_constant_affine_power
    {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {p H : Expr}
    (hp : ∀ (env : String → 𝕜) u, TermIsDefined I P (Function.update env "x" u) p = TermIsDefined I P env p)
    (hv : ∀ (env : String → 𝕜) u, exprValue I P (Function.update env "x" u) p = exprValue I P env p)
    (hpHole : containsNoIntegral ["I1"] (.pow (.var "d") p) = true) :
    ReductionHoldsForAllExponents I P "x" [.eq (.var "e") (.int 0)]
      (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) p) H)
      (.app2 .mul (.pow (.var "d") p) (.var "I1")) [("I1", H)] := by
  refine L.reduction_holds_of_factor_derivative_zero ⟨by decide, hpHole⟩ fun env hc t ht => ?_
  have ht := ht.self_of_nhds
  have he : env "e" = 0 := by simpa [AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] using hc
  simp only [TermIsDefined, exprValue, Expr.closed, hp, hv, he, Function.update_of_ne, Function.update_self,
    String.reduceEq, ne_eq, not_false_eq_true, zero_mul, add_zero, true_and, false_and, false_or] at ht
  refine ⟨⟨ht.2, trivial⟩, ?_, ?_, ?_⟩
  · simpa [TermIsDefined, exprValue, hp, hv, Expr.closed, Function.update_of_ne] using ht.1
  · simpa [exprValue, hv, Expr.closed, Function.update_of_ne, String.reduceEq] using
      (hasDerivAt_const t (exprValue I P env (.pow (.var "d") p)))
  · simp [exprValue, hv, Expr.closed, Function.update_of_ne, he, String.reduceEq]

end OSR.Toolkit

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology OSR.FractionalPower.RealCounterexample

def quadraticPowerResidual (p : Expr) : Expr :=
  .pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
    (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) p

/-- At zero slope, take the unchanged constant affine power outside the integral. -/
def rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower : CalculusRule :=
  { rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower"
    shape := .antiderivRec
    result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
    integrals := [("I1", quadraticPowerResidual (.var "p"))]
    conditions := [.eq (.var "e") (.int 0)] }

theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower_holds_real :
    rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower.HoldsForAllExponents .real :=
  InterpretationLaws.real.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide)

theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower_holds_complex :
    rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtConstantAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  InterpretationLaws.complex.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide)

/-- At zero slope, take the unchanged constant affine power outside the integral. -/
def rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower : CalculusRule :=
  { rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower"
    result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
    integrals := [("I1", quadraticPowerResidual (.var "p"))]
    conditions := [.eq (.var "e") (.int 0)] }

theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower_holds_real :
    rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower.HoldsForAllExponents .real :=
  InterpretationLaws.real.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide)

theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower_holds_complex :
    rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  InterpretationLaws.complex.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide)

/-- At zero slope, take the unchanged constant affine power outside the integral. -/
def rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower : CalculusRule :=
  { rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower"
    result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
    integrals := [("I1", quadraticPowerResidual (.var "p"))]
    conditions := [.eq (.var "e") (.int 0)] }

theorem rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower_holds_real :
    rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower.HoldsForAllExponents .real :=
  InterpretationLaws.real.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide)

theorem rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower_holds_complex :
    rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtConstantAffinePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  InterpretationLaws.complex.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide)

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])


private theorem affine_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))


private theorem affine_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

/-- The release selectors, without coefficient guards from shape matching. -/
def rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten : CalculusRule :=
  { rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm with
    id := "integration.rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)] }

/-- At zero slope the printed reciprocal has a zero denominator on a regular source chart. -/
theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real] with v hv
    real_defined [r, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, hv, hv.ne']
  · real_defined [r, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- At zero slope the printed reciprocal has a zero denominator on a regular source chart. -/
theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten_not_holds_complex :
    ¬ rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_
  · complex_defined [r, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env, Complex.cpow_natCast]
  · filter_upwards [affine_complex] with v hv
    complex_defined [r, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env, Complex.cpow_natCast, hv, Complex.slitPlane_ne_zero hv]
  · complex_defined [r, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm, env, Complex.cpow_natCast]

/-- The release selectors, without coefficient guards from shape matching. -/
def rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  { rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .gt (.var "m") (.int 0),
      .gt (.int 1) (.var "m"),
      .int (.app2 .mul (.int 2) (.var "p"))] }

/-- At zero slope the printed reciprocal has a zero denominator on a regular source chart. -/
theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 1 / 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real] with v hv
    real_defined [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, hv, hv.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- At zero slope the printed reciprocal has a zero denominator on a regular source chart. -/
theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then 1 / 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, Complex.cpow_natCast]
  · filter_upwards [affine_complex] with v hv
    complex_defined [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, Complex.cpow_natCast, hv, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction, env, Complex.cpow_natCast]

/-- The release selectors, without coefficient guards from shape matching. -/
def rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  { rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .gt (.int 0) (.var "m"),
      .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0),
      .int (.app2 .mul (.int 2) (.var "p"))] }

/-- At zero slope the printed reciprocal has a zero denominator on a regular source chart. -/
theorem rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then -2 else if s = "p" then -(1 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, env] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [affine_real] with v hv
    real_defined [r, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, hv, hv.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- At zero slope the printed reciprocal has a zero denominator on a regular source chart. -/
theorem rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := fun s => if s = "e" ∨ s = "c" then 0 else if s = "m" then -2 else if s = "p" then -(1 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, env] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, env, Complex.cpow_natCast]
  · filter_upwards [affine_complex] with v hv
    complex_defined [r, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, env, Complex.cpow_natCast, hv, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, env, Complex.cpow_natCast]

end OSR.Rubi
