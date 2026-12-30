module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules004To075AndVersion4_16Rules018To118
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.ReductionGivenDerivative
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# The written affine and quadratic order-raising reductions at a double root

At the sample quadratic `1 + 2 x + x²`, the integrand is regular near `0`.
The written result divides by the discriminant, which vanishes identically.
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
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem affine_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem affine_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

/-- The release reduction has no discriminant guard. -/
def rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:71"
    conditions := [.gt (.int (-1)) (.var "p"),
      .gt (.var "m") (.int 0),
      .or (.gt (.int 1) (.var "m")) (.int (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))),
      .or (.gt (.int 1) (.var "m")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))),
      .or (.gt (.int 1) (.var "m")) (.ne (.var "m") (.int 2)),
      .ne (.var "e") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The repeated root makes the written ℝ result undefined, although the source is regular near zero. -/
theorem rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -4 else if s = "m" then 3 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReduction, env, Function.update, hv, hv.ne', hl, hl.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The repeated root makes the written ℂ result undefined, although the source is regular near zero. -/
theorem rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -4 else if s = "m" then 3 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReduction, env, hv, Complex.slitPlane_ne_zero hv, hl, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReduction, env]

/-- The release reduction has no discriminant guard. -/
def rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:72"
    conditions := [.gt (.int (-1)) (.var "p"),
      .gt (.var "m") (.int 1),
      .ne (.var "e") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The repeated root makes the written ℝ result undefined, although the source is regular near zero. -/
theorem rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "m" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReduction, env, Function.update, hv, hv.ne', hl, hl.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The repeated root makes the written ℂ result undefined, although the source is regular near zero. -/
theorem rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else if s = "m" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReduction, env, hv, Complex.slitPlane_ne_zero hv, hl, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReduction, env]

namespace AffinePrimitive

abbrev v := Expr.var
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev aa := add (v "d") (mul (v "e") (v "x"))
abbrev qq := add (add (v "a") (mul (v "b") (v "x"))) (mul (v "c") (.pow (v "x") (.int 2)))
abbrev dd := add (v "b") (mul (mul (.int 2) (v "c")) (v "x"))
abbrev mp := add (v "m") (.int 1)
abbrev pn := add (v "p") (.int (-1))
abbrev inv := Expr.pow (mul mp (v "e")) (.int (-1))
abbrev prim := mul inv (mul (.pow aa mp) (.pow qq (v "p")))
abbrev coeff := mul (.int (-1)) (mul inv (v "p"))
abbrev resid := mul (.pow aa mp) (mul dd (.pow qq pn))

open OSR.Toolkit in
private theorem lower_quadratic {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {cs : List Condition}
    (h : ∀ env, AllConditionsHold I P env cs → env "m" + 1 ≠ 0 ∧ env "e" ≠ 0) :
    ReductionHoldsForAllExponents I P "x" cs (mul (.pow aa (v "m")) (.pow qq (v "p")))
      (add prim (mul coeff (v "I1"))) [("I1", resid)] := by
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc t hF => ?_
  let K := L.pow
  let A := fun x => env "d" + env "e" * x
  let Q := fun x => env "a" + env "b" * x + env "c" * x ^ 2
  let D := env "b" + 2 * env "c" * t
  let m := env "m"
  let p := env "p"
  let j := ((m + 1) * env "e")⁻¹
  have hj := mul_ne_zero (h env hc).1 (h env hc).2
  have ha : P.powDefined (A t) m := by simpa [exprValue, Function.update, A, m] using hF.1.2.2
  have hq : P.powDefined (Q t) p := by simpa [exprValue, Function.update, Q, p] using hF.2.2.2
  have ha' := K.defined_add_one ha
  have hq' := K.defined_add_neg_one hq
  have dA := K.hasDerivAt_affine_pow_sub_one ha'
  rw [show m + 1 - 1 = m by ring] at dA
  have dQ := K.hasDerivAt_comp (f := Q) hq (hasDerivAt_trinomial (env "a") (env "b") (env "c") t)
  have d := (dA.mul dQ).const_mul j
  refine ⟨j * (((m + 1) * P.pow (A t) m * env "e") * P.pow (Q t) p +
      P.pow (A t) (m + 1) * (p * P.pow (Q t) (p - 1) * D)), ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [exprValue, Function.update, A, Q, D, m, p, j] using d
  · exact L.hasDerivAt_zero_of_isConstantCoefficient (by decide) _ _
  · simp [TermIsDefined, exprValue, Expr.closed, Function.update, ha', hq, hj, A, Q, m, p]
  · simp [TermIsDefined, exprValue, Function.update, hj]
  · simp [TermIsDefined, exprValue, Expr.closed, Function.update, ha', hq', A, Q, m, p]
  · simp only [exprValue, Function.update, String.reduceEq, dite_true, dite_false,
      Int.cast_one, Int.cast_neg, Int.cast_ofNat, zpow_neg, zpow_ofNat, pow_one, Q, A, D, p, m, j]
    rw [← sub_eq_add_neg]
    generalize hz : (env "m" + 1) * env "e" = z at hj ⊢
    field_simp
    subst z
    ring

end AffinePrimitive

open AffinePrimitive

/-- Integrate the affine power first, then differentiate the quadratic factor.
The residual lowers the quadratic order without dividing by its discriminant. -/
def rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrintedByAffinePrimitive : CalculusRule :=
  { rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted with
    id := rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted.id ++ "ByAffinePrimitive"
    result := add prim (mul coeff (v "I1"))
    integrals := [("I1", resid)]
    conditions := rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted.conditions }

theorem rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrintedByAffinePrimitive_holds_real :
    rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrintedByAffinePrimitive.HoldsForAllExponents .real :=
  lower_quadratic InterpretationLaws.real (cs := rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrintedByAffinePrimitive.conditions) (by
    intro env hc
    simp [rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrintedByAffinePrimitive, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real] at hc
    exact ⟨by linarith only [hc.2.1], hc.2.2.2.2.2.1⟩)

theorem rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrintedByAffinePrimitive_holds_complex :
    rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrintedByAffinePrimitive.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  lower_quadratic InterpretationLaws.complex (cs := rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrintedByAffinePrimitive.conditions) (by
    intro env hc
    simp [rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrintedByAffinePrimitive, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionAsPrinted, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.complex] at hc
    refine ⟨fun hz => ?_, hc.2.2.2.2.2.1⟩
    have hr := congrArg Complex.re hz
    simp at hr
    linarith only [hc.2.1.2, hr])

/-- Integrate the affine power first, then differentiate the quadratic factor.
The residual lowers the quadratic order without dividing by its discriminant. -/
def rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrintedByAffinePrimitive : CalculusRule :=
  { rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted with
    id := rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted.id ++ "ByAffinePrimitive"
    result := add prim (mul coeff (v "I1"))
    integrals := [("I1", resid)]
    conditions := rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted.conditions }

theorem rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrintedByAffinePrimitive_holds_real :
    rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrintedByAffinePrimitive.HoldsForAllExponents .real :=
  lower_quadratic InterpretationLaws.real (cs := rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrintedByAffinePrimitive.conditions) (by
    intro env hc
    simp [rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrintedByAffinePrimitive, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real] at hc
    exact ⟨by linarith only [hc.2.1], hc.2.2.1⟩)

theorem rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrintedByAffinePrimitive_holds_complex :
    rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrintedByAffinePrimitive.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  lower_quadratic InterpretationLaws.complex (cs := rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrintedByAffinePrimitive.conditions) (by
    intro env hc
    simp [rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrintedByAffinePrimitive, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionAsPrinted, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.complex] at hc
    refine ⟨fun hz => ?_, hc.2.2.1⟩
    have hr := congrArg Complex.re hz
    simp at hr
    linarith only [hc.2.1.2, hr])

end OSR.Rubi
