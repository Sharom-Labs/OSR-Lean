module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules001To042
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ReductionExponent
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! The power-raising integration by parts uses a divisor `f (m+1)`.
The exponential and trigonometric factors do not remove that divisor. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

private def minusOneExpSample {K : Type} [Ring K] (s : String) : K :=
  if s = "m" then -1 else if s = "F" then 2 else 1

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, intValue?_eq_some_iff,
    Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    PrincipalDomain.complex, PowerExtension.complex, assignmentWithIntegralValues,
    Complex.mem_slitPlane_iff])

/-- The release rule without any added denominator test. -/
def rubi04_07_07Rule041XPowerTimesExpTimesSinReductionAsPrinted : CalculusRule := { rubi04_07_07Rule041XPowerTimesExpTimesSinReduction with
  id := "integration.rubi04_07_07Rule041XPowerTimesExpTimesSinReductionAsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m:41" }

/-- With `m = −1`, `F = 2`, and unit remaining parameters, the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi04_07_07Rule041XPowerTimesExpTimesSinReductionAsPrinted_not_holds_real : ¬ rubi04_07_07Rule041XPowerTimesExpTimesSinReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi04_07_07Rule041XPowerTimesExpTimesSinReductionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (minusOneExpSample (K := ℝ)) 1 ?_ ?_ ?_
  · intro i hi
    simp only [r, rubi04_07_07Rule041XPowerTimesExpTimesSinReductionAsPrinted, rubi04_07_07Rule041XPowerTimesExpTimesSinReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi04_07_07Rule041XPowerTimesExpTimesSinReductionAsPrinted, rubi04_07_07Rule041XPowerTimesExpTimesSinReduction, minusOneExpSample]
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    real_defined [r, rubi04_07_07Rule041XPowerTimesExpTimesSinReductionAsPrinted, rubi04_07_07Rule041XPowerTimesExpTimesSinReduction, minusOneExpSample, Function.update, hv, hv.ne',
      FieldInterpretation.real, PowerExtension.real]
  · intro Φ
    real_defined [r, rubi04_07_07Rule041XPowerTimesExpTimesSinReductionAsPrinted, rubi04_07_07Rule041XPowerTimesExpTimesSinReduction, minusOneExpSample, FieldInterpretation.real, PowerExtension.real,
      Complex.cpow_zero, Complex.cpow_neg_one]

/-- With `m = −1`, `F = 2`, and unit remaining parameters, the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi04_07_07Rule041XPowerTimesExpTimesSinReductionAsPrinted_not_holds_complex : ¬ rubi04_07_07Rule041XPowerTimesExpTimesSinReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi04_07_07Rule041XPowerTimesExpTimesSinReductionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (minusOneExpSample (K := ℂ)) 1 ?_ ?_ ?_
  · intro i hi
    simp only [r, rubi04_07_07Rule041XPowerTimesExpTimesSinReductionAsPrinted, rubi04_07_07Rule041XPowerTimesExpTimesSinReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi04_07_07Rule041XPowerTimesExpTimesSinReductionAsPrinted, rubi04_07_07Rule041XPowerTimesExpTimesSinReduction, minusOneExpSample]
  · have h : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])
    filter_upwards [h] with v hv
    complex_defined [r, rubi04_07_07Rule041XPowerTimesExpTimesSinReductionAsPrinted, rubi04_07_07Rule041XPowerTimesExpTimesSinReduction, minusOneExpSample, Complex.mem_slitPlane_iff.mp hv, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi04_07_07Rule041XPowerTimesExpTimesSinReductionAsPrinted, rubi04_07_07Rule041XPowerTimesExpTimesSinReduction, minusOneExpSample, FieldInterpretation.real, PowerExtension.real,
      Complex.cpow_zero, Complex.cpow_neg_one]

/-- The release rule without any added denominator test. -/
def rubi04_07_07Rule042XPowerTimesExpTimesCosReductionAsPrinted : CalculusRule := { rubi04_07_07Rule042XPowerTimesExpTimesCosReduction with
  id := "integration.rubi04_07_07Rule042XPowerTimesExpTimesCosReductionAsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m:42" }

/-- With `m = −1`, `F = 2`, and unit remaining parameters, the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi04_07_07Rule042XPowerTimesExpTimesCosReductionAsPrinted_not_holds_real : ¬ rubi04_07_07Rule042XPowerTimesExpTimesCosReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi04_07_07Rule042XPowerTimesExpTimesCosReductionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (minusOneExpSample (K := ℝ)) 1 ?_ ?_ ?_
  · intro i hi
    simp only [r, rubi04_07_07Rule042XPowerTimesExpTimesCosReductionAsPrinted, rubi04_07_07Rule042XPowerTimesExpTimesCosReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi04_07_07Rule042XPowerTimesExpTimesCosReductionAsPrinted, rubi04_07_07Rule042XPowerTimesExpTimesCosReduction, minusOneExpSample]
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    real_defined [r, rubi04_07_07Rule042XPowerTimesExpTimesCosReductionAsPrinted, rubi04_07_07Rule042XPowerTimesExpTimesCosReduction, minusOneExpSample, Function.update, hv, hv.ne',
      FieldInterpretation.real, PowerExtension.real]
  · intro Φ
    real_defined [r, rubi04_07_07Rule042XPowerTimesExpTimesCosReductionAsPrinted, rubi04_07_07Rule042XPowerTimesExpTimesCosReduction, minusOneExpSample, FieldInterpretation.real, PowerExtension.real,
      Complex.cpow_zero, Complex.cpow_neg_one]

/-- With `m = −1`, `F = 2`, and unit remaining parameters, the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi04_07_07Rule042XPowerTimesExpTimesCosReductionAsPrinted_not_holds_complex : ¬ rubi04_07_07Rule042XPowerTimesExpTimesCosReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi04_07_07Rule042XPowerTimesExpTimesCosReductionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (minusOneExpSample (K := ℂ)) 1 ?_ ?_ ?_
  · intro i hi
    simp only [r, rubi04_07_07Rule042XPowerTimesExpTimesCosReductionAsPrinted, rubi04_07_07Rule042XPowerTimesExpTimesCosReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi04_07_07Rule042XPowerTimesExpTimesCosReductionAsPrinted, rubi04_07_07Rule042XPowerTimesExpTimesCosReduction, minusOneExpSample]
  · have h : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])
    filter_upwards [h] with v hv
    complex_defined [r, rubi04_07_07Rule042XPowerTimesExpTimesCosReductionAsPrinted, rubi04_07_07Rule042XPowerTimesExpTimesCosReduction, minusOneExpSample, Complex.mem_slitPlane_iff.mp hv, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi04_07_07Rule042XPowerTimesExpTimesCosReductionAsPrinted, rubi04_07_07Rule042XPowerTimesExpTimesCosReduction, minusOneExpSample, FieldInterpretation.real, PowerExtension.real,
      Complex.cpow_zero, Complex.cpow_neg_one]

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- At `m = −1`, subtract the constant term of the numerator and separate the simple pole. -/
def rubi04_07_07Rule041XPowerTimesExpTimesSinReductionBySubtractingThePole : CalculusRule :=
  let numerator : Expr := .app2 .mul
    (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
    (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))
  let atZero : Expr := .app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.var "a"))) (.app1 .sin (.var "d"))
  let pole : Expr := .pow (.app2 .mul (.var "f") (.var "x")) (.int (-1))
  { rubi04_07_07Rule041XPowerTimesExpTimesSinReduction with
    id := "integration.rubi04_07_07Rule041XPowerTimesExpTimesSinReductionBySubtractingThePole"
    result := .app2 .add (.var "I1") (.app2 .mul atZero (.var "I2"))
    integrals := [("I1", .app2 .mul (.app2 .sub numerator atZero) pole), ("I2", pole)]
    conditions := .eq (.var "m") (.int (-1)) :: rubi04_07_07Rule041XPowerTimesExpTimesSinReduction.conditions }

theorem rubi04_07_07Rule041XPowerTimesExpTimesSinReductionBySubtractingThePole_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule041XPowerTimesExpTimesSinReductionBySubtractingThePole.conditions rubi04_07_07Rule041XPowerTimesExpTimesSinReductionBySubtractingThePole.body rubi04_07_07Rule041XPowerTimesExpTimesSinReductionBySubtractingThePole.result rubi04_07_07Rule041XPowerTimesExpTimesSinReductionBySubtractingThePole.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi04_07_07Rule041XPowerTimesExpTimesSinReductionBySubtractingThePole) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_07_07Rule041XPowerTimesExpTimesSinReductionBySubtractingThePole, rubi04_07_07Rule041XPowerTimesExpTimesSinReduction,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm,
    List.map_cons, List.map_nil, Expr.varList, List.cons_append, List.nil_append, Bool.false_and, Bool.and_false,
    Bool.false_eq_true, false_and, false_or] at hc hF hN ⊢
  rw [hc.1] at hF ⊢
  have hn := L.pow.ne_zero _ _ hF.1
  have hcb : env "b" * env "c" ≠ 0 := mul_ne_zero hc.2.2.2.2.1 hc.2.2.2.1
  obtain ⟨hln, hpower⟩ := K.defined (env "F") (env "a" * env "c") (env "b" * env "c") 0 x
    (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inl hcb)
  have hconst := hpower (env "c" * env "a")
  have hpow (u : 𝕜) : P.pow u (-1) = u⁻¹ := by simpa using L.pow.pow_int u (-1)
  rw [hpow]
  repeat' apply And.intro
  all_goals try (solve | exact hF.2 | assumption | simp)
  simp only [pow_one, zpow_one, sub_mul, sub_add_cancel]
  ac_rfl

theorem rubi04_07_07Rule041XPowerTimesExpTimesSinReductionBySubtractingThePole_holds_real : rubi04_07_07Rule041XPowerTimesExpTimesSinReductionBySubtractingThePole.HoldsForAllExponents .real :=
  rubi04_07_07Rule041XPowerTimesExpTimesSinReductionBySubtractingThePole_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi04_07_07Rule041XPowerTimesExpTimesSinReductionBySubtractingThePole_holds_complex : rubi04_07_07Rule041XPowerTimesExpTimesSinReductionBySubtractingThePole.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide)
    (rubi04_07_07Rule041XPowerTimesExpTimesSinReductionBySubtractingThePole_holds_of_laws InterpretationLaws.complex (.complex .none))

/-- At `m = −1`, subtract the constant term of the numerator and separate the simple pole. -/
def rubi04_07_07Rule042XPowerTimesExpTimesCosReductionBySubtractingThePole : CalculusRule :=
  let numerator : Expr := .app2 .mul
    (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
    (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))
  let atZero : Expr := .app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.var "a"))) (.app1 .cos (.var "d"))
  let pole : Expr := .pow (.app2 .mul (.var "f") (.var "x")) (.int (-1))
  { rubi04_07_07Rule042XPowerTimesExpTimesCosReduction with
    id := "integration.rubi04_07_07Rule042XPowerTimesExpTimesCosReductionBySubtractingThePole"
    result := .app2 .add (.var "I1") (.app2 .mul atZero (.var "I2"))
    integrals := [("I1", .app2 .mul (.app2 .sub numerator atZero) pole), ("I2", pole)]
    conditions := .eq (.var "m") (.int (-1)) :: rubi04_07_07Rule042XPowerTimesExpTimesCosReduction.conditions }

theorem rubi04_07_07Rule042XPowerTimesExpTimesCosReductionBySubtractingThePole_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule042XPowerTimesExpTimesCosReductionBySubtractingThePole.conditions rubi04_07_07Rule042XPowerTimesExpTimesCosReductionBySubtractingThePole.body rubi04_07_07Rule042XPowerTimesExpTimesCosReductionBySubtractingThePole.result rubi04_07_07Rule042XPowerTimesExpTimesCosReductionBySubtractingThePole.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi04_07_07Rule042XPowerTimesExpTimesCosReductionBySubtractingThePole) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_07_07Rule042XPowerTimesExpTimesCosReductionBySubtractingThePole, rubi04_07_07Rule042XPowerTimesExpTimesCosReduction,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm,
    List.map_cons, List.map_nil, Expr.varList, List.cons_append, List.nil_append, Bool.false_and, Bool.and_false,
    Bool.false_eq_true, false_and, false_or] at hc hF hN ⊢
  rw [hc.1] at hF ⊢
  have hn := L.pow.ne_zero _ _ hF.1
  have hcb : env "b" * env "c" ≠ 0 := mul_ne_zero hc.2.2.2.2.1 hc.2.2.2.1
  obtain ⟨hln, hpower⟩ := K.defined (env "F") (env "a" * env "c") (env "b" * env "c") 0 x
    (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inl hcb)
  have hconst := hpower (env "c" * env "a")
  have hpow (u : 𝕜) : P.pow u (-1) = u⁻¹ := by simpa using L.pow.pow_int u (-1)
  rw [hpow]
  repeat' apply And.intro
  all_goals try (solve | exact hF.2 | assumption | simp)
  simp only [pow_one, zpow_one, sub_mul, sub_add_cancel]
  ac_rfl

theorem rubi04_07_07Rule042XPowerTimesExpTimesCosReductionBySubtractingThePole_holds_real : rubi04_07_07Rule042XPowerTimesExpTimesCosReductionBySubtractingThePole.HoldsForAllExponents .real :=
  rubi04_07_07Rule042XPowerTimesExpTimesCosReductionBySubtractingThePole_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi04_07_07Rule042XPowerTimesExpTimesCosReductionBySubtractingThePole_holds_complex : rubi04_07_07Rule042XPowerTimesExpTimesCosReductionBySubtractingThePole.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide)
    (rubi04_07_07Rule042XPowerTimesExpTimesCosReductionBySubtractingThePole_holds_of_laws InterpretationLaws.complex (.complex .none))

end

end OSR.Rubi
