module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.IntegerPowerShift
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Rubi section 4.1.1.2: reduction formulas with powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction.conditions rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction.body rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction.result rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "I2" = I2, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  obtain ⟨n0, n1, f0⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  have s0 : P.powDefined (g * I.cos (e + f * x)) (p + 2) ∧ P.pow (g * I.cos (e + f * x)) (p + 2) = P.pow (g * I.cos (e + f * x)) (p) * (g * I.cos (e + f * x)) ^ 2 := by
    have := L.pow_shift_int H1 (2) (q := p + 2) (by push_cast; ring)
    simpa using this
  have s1 : P.powDefined (g * I.cos (e + f * x)) (p + 1) ∧ P.pow (g * I.cos (e + f * x)) (p + 1) = P.pow (g * I.cos (e + f * x)) (p) * (g * I.cos (e + f * x)) := by
    have := L.pow_shift_int H1 (1) (q := p + 1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (a + b * I.sin (e + f * x)) (m + 1) ∧ P.pow (a + b * I.sin (e + f * x)) (m + 1) = P.pow (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x)) := by
    have := L.pow_shift_int H2 (1) (q := m + 1) (by push_cast; ring)
    simpa using this
  have w0 : (p + 1 + -1 : 𝕜) = p := by ring
  have w1 : (m + 1 + -1 : 𝕜) = m := by ring
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2
  simp only [w0, w1, s0.1, s0.2, s1.1, s1.2, t0.1, t0.2, H1, H2, true_and, and_true]
  generalize P.pow (g * I.cos (e + f * x)) p = X
  generalize P.pow (a + b * I.sin (e + f * x)) m = Y
  have sq := L.fn.sq (e + f * x)
  generalize I.sin (e + f * x) = S at *
  generalize I.cos (e + f * x) = C at *
  obtain ⟨g0, c0⟩ := mul_ne_zero_iff.1 a0
  have hS : 1 + -1 * S ≠ 0 := fun h => c0 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination sq + (1 + S) * h))
  have n0p : a + -b ≠ 0 := fun h => n0 (by linear_combination h)
  refine ⟨by simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true, not_or, neg_mul, one_mul] at *; tauto, ?_⟩
  have q2 : C ^ 2 = (1 + -1 * S) * (1 + S) := by linear_combination sq
  field_simp
  grind

theorem rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

local macro "complex_result_domain" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, ComplexFunctions.sqrt,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    assignmentWithIntegralValues])

/-- Preserve the literal reduction under the released pattern tests. -/
def rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAsPrinted : CalculusRule :=
  { rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction with
    id := rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m:34"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .int (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2)),
      .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2)),
      .ne (.var "g") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0)] }

/-- The literal term is undefined at `0` with `p = -1`, although the source is regular. -/
theorem rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAsPrinted_not_holds_real :
    ¬ rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "p" then -1 else if s = "a" then 2 else if s = "e" then 0 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (0 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAsPrinted, rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction, env] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAsPrinted, rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction, env]
  · have hQ : ∀ᶠ v : ℝ in 𝓝 0, 0 < 2 + Real.sin v :=
      (show ContinuousAt (fun v : ℝ => 2 + Real.sin v) 0 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hX : ∀ᶠ v : ℝ in 𝓝 0, 0 < Real.cos v :=
      (show ContinuousAt (fun v : ℝ => Real.cos v) 0 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hQ, hX] with v hQ hX
    real_defined [r, rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAsPrinted, rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction, env, hQ, hX, hQ.ne', hX.ne']
  · intro Φ
    real_defined [r, rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAsPrinted, rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction, env]

/-- The literal term is undefined at `0` with `p = -1`, although the source is regular. -/
theorem rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAsPrinted_not_holds_complex :
    ¬ rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "p" then -1 else if s = "a" then 2 else if s = "e" then 0 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (0 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAsPrinted, rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction, env] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_result_domain [r, rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAsPrinted, rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction, env]
  · have hQ : ∀ᶠ v : ℂ in 𝓝 0, 2 + Complex.sin v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 2 + Complex.sin v) 0 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hX : ∀ᶠ v : ℂ in 𝓝 0, Complex.cos v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => Complex.cos v) 0 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hQ, hX] with v hQ hX
    complex_result_domain [r, rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAsPrinted, rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction, env, hQ, hX, Complex.slitPlane_ne_zero hQ, Complex.slitPlane_ne_zero hX]
  · intro Φ
    complex_result_domain [r, rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAsPrinted, rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction, env]

end

end OSR.Rubi
