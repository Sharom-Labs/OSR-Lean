module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Toolkit.Sine
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules002To013WithPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules014To025WithPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules026To046WithPowersOfLinearInSinOrCos
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Syntax
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings

def rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))))) (.int 0),
    .ne (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13113
  description := "RUBI 4.1.3.1 #5"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):5" "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#5"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_complex_integer_exponents_second_proof : rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.body rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.result
  refine antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.complex _ _ ?_
  intro env hcs t hF
  rcases hm : FieldInterpretation.complex.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.complex.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.complex.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.complex.toInt?_eq _ _).mp hn
  have u0 : FieldInterpretation.complex.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : FieldInterpretation.complex.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have intNeg3 : FieldInterpretation.complex.toInt? (-3 : ℂ) = some (-3) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : FieldInterpretation.complex.toInt? (-2 : ℂ) = some (-2) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.complex.toInt? (0 : ℂ) = some (0) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.complex.toInt? (1 : ℂ) = some (1) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.complex.toInt? (2 : ℂ) = some (2) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.complex.toInt? (3 : ℂ) = some (3) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.complex.toInt? (4 : ℂ) = some (4) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have g2 := hcs (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))))) (.int 0)) (by simp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have g3 := hcs (.ne (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g3
  have g4 := hcs (.ne (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int 0)) (by simp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g4
  have gb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval] at gb
  have hdom := hF.self_of_nhds
  trigSimp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domm : m < 0 → ((env "a" + (env "b" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okm : ((env "a" + (env "b" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (domm h); exact Or.inr (by omega)
  have domn : n < 0 → ((env "c" + (env "d" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okn : ((env "c" + (env "d" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (domn h); exact Or.inr (by omega)
  have negm9 : m < 0 → ((env "a" + (env "b" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm9 : ((env "a" + (env "b" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (negm9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm9 posm9
  have negn9 : n < 0 → ((env "c" + (env "d" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domn
  have posn9 : ((env "c" + (env "d" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ n := by
    by_cases h : n < 0
    · exact Or.inl (negn9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negn9 posn9
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, derivativeExpr]
    have trig : (FieldInterpretation.complex.sin ((env "e" + (env "f" * t))))^2 + (FieldInterpretation.complex.cos ((env "e" + (env "f" * t))))^2 = 1 := Complex.sin_sq_add_cos_sq _
    have weightedm8 := cast_succ_mul_zpow_succ ((env "a" + (env "b" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) (m - 1)
    simp only [show (m - 1) + 1 = m by omega] at weightedm8
    rw [← em] at weightedm8
    have scaledm8 := zpow_succ_mul_self_eq ((env "a" + (env "b" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) (m - 1)
    simp only [show (m - 1) + 1 = m by omega] at scaledm8
    have weightedn8 := cast_succ_mul_zpow_succ ((env "c" + (env "d" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) (n - 1)
    simp only [show (n - 1) + 1 = n by omega] at weightedn8
    rw [← en] at weightedn8
    have scaledn8 := zpow_succ_mul_self_eq ((env "c" + (env "d" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) (n - 1)
    simp only [show (n - 1) + 1 = n by omega] at scaledn8
    generalize ((env "a" + (env "b" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t))))))^(m - 1) = M8 at weightedm8 scaledm8 ⊢
    generalize ((env "a" + (env "b" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t))))))^m = M9 at weightedm8 scaledm8 ⊢
    generalize ((env "c" + (env "d" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t))))))^(n - 1) = N8 at weightedn8 scaledn8 ⊢
    generalize ((env "c" + (env "d" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t))))))^n = N9 at weightedn8 scaledn8 ⊢
    field_simp
    generalize FieldInterpretation.complex.sin (env "e"+env "f"*t) = S at trig weightedm8 weightedn8 ⊢
    generalize FieldInterpretation.complex.cos (env "e"+env "f"*t) = C at trig ⊢
    have hfac1 : env "b"^2*C^2 = (env "a"-env "b"*S)*(env "a"+env "b"*S) := by
      linear_combination env "b"^2*trig - g1
    have hac : env "a"*env "c"+env "b"*env "d" = 0 := by
      apply (mul_left_cancel₀ gb)
      linear_combination env "a"*g0-env "d"*g1
    have hfac2 : env "b"*env "d"*C^2 = -(env "a"+env "b"*S)*(env "c"+env "d"*S) := by
      linear_combination env "b"*env "d"*trig + hac + S*g0
    have hmC : env "m"*M8*env "b"^2*C^2 = env "m"*M9*(env "a"-env "b"*S) := by
      linear_combination env "m"*M8*hfac1 - (env "a"-env "b"*S)*weightedm8
    have hnC : env "n"*N8*env "b"*env "d"*C^2 = -(env "n"*N9*(env "a"+env "b"*S)) := by
      linear_combination env "n"*N8*hfac2 + (env "a"+env "b"*S)*weightedn8
    apply (mul_left_cancel₀ gb)
    linear_combination M9*N9*g2 + env "B"*N9*hmC + env "B"*M9*hnC

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_real_integer_exponents_second_proof : rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.body rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.result
  refine antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real _ _ ?_
  intro env hcs t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have u0 : FieldInterpretation.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : FieldInterpretation.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have intNeg3 : FieldInterpretation.real.toInt? (-3 : ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0 : ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1 : ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2 : ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3 : ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4 : ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have g2 := hcs (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))))) (.int 0)) (by simp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have g3 := hcs (.ne (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g3
  have g4 := hcs (.ne (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int 0)) (by simp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g4
  have gb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval] at gb
  have hdom := hF.self_of_nhds
  trigSimp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domm : m < 0 → ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okm : ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (domm h); exact Or.inr (by omega)
  have domn : n < 0 → ((env "c" + (env "d" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okn : ((env "c" + (env "d" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (domn h); exact Or.inr (by omega)
  have negm9 : m < 0 → ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm9 : ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (negm9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm9 posm9
  have negn9 : n < 0 → ((env "c" + (env "d" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domn
  have posn9 : ((env "c" + (env "d" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ n := by
    by_cases h : n < 0
    · exact Or.inl (negn9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negn9 posn9
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, derivativeExpr]
    have trig : (FieldInterpretation.real.sin ((env "e" + (env "f" * t))))^2 + (FieldInterpretation.real.cos ((env "e" + (env "f" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have weightedm8 := cast_succ_mul_zpow_succ ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) (m - 1)
    simp only [show (m - 1) + 1 = m by omega] at weightedm8
    rw [← em] at weightedm8
    have scaledm8 := zpow_succ_mul_self_eq ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) (m - 1)
    simp only [show (m - 1) + 1 = m by omega] at scaledm8
    have weightedn8 := cast_succ_mul_zpow_succ ((env "c" + (env "d" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) (n - 1)
    simp only [show (n - 1) + 1 = n by omega] at weightedn8
    rw [← en] at weightedn8
    have scaledn8 := zpow_succ_mul_self_eq ((env "c" + (env "d" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) (n - 1)
    simp only [show (n - 1) + 1 = n by omega] at scaledn8
    generalize ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^(m - 1) = M8 at weightedm8 scaledm8 ⊢
    generalize ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^m = M9 at weightedm8 scaledm8 ⊢
    generalize ((env "c" + (env "d" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^(n - 1) = N8 at weightedn8 scaledn8 ⊢
    generalize ((env "c" + (env "d" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^n = N9 at weightedn8 scaledn8 ⊢
    field_simp
    generalize FieldInterpretation.real.sin (env "e"+env "f"*t) = S at trig weightedm8 weightedn8 ⊢
    generalize FieldInterpretation.real.cos (env "e"+env "f"*t) = C at trig ⊢
    have hfac1 : env "b"^2*C^2 = (env "a"-env "b"*S)*(env "a"+env "b"*S) := by
      linear_combination env "b"^2*trig - g1
    have hac : env "a"*env "c"+env "b"*env "d" = 0 := by
      apply (mul_left_cancel₀ gb)
      linear_combination env "a"*g0-env "d"*g1
    have hfac2 : env "b"*env "d"*C^2 = -(env "a"+env "b"*S)*(env "c"+env "d"*S) := by
      linear_combination env "b"*env "d"*trig + hac + S*g0
    have hmC : env "m"*M8*env "b"^2*C^2 = env "m"*M9*(env "a"-env "b"*S) := by
      linear_combination env "m"*M8*hfac1 - (env "a"-env "b"*S)*weightedm8
    have hnC : env "n"*N8*env "b"*env "d"*C^2 = -(env "n"*N9*(env "a"+env "b"*S)) := by
      linear_combination env "n"*N8*hfac2 + (env "a"+env "b"*S)*weightedn8
    apply (mul_left_cancel₀ gb)
    linear_combination M9*N9*g2 + env "B"*N9*hmC + env "B"*M9*hnC

end

section
open OSR OSR.Toolkit

theorem rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.Holds .real := by
  show rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerateCopy.Holds .real
  exact rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_real_integer_exponents_second_proof

theorem rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.Holds .complex := by
  show rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerateCopy.Holds .complex
  exact rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_complex_integer_exponents_second_proof

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_03_01Rule021PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_03_01Rule006SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.3.1 #5: closed form. -/
theorem rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerateCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerateCopy.conditions
      rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerateCopy.body
      rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerateCopy.result := by
  intro env hcs t hF
  simp [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerateCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, he2, he3, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).congr_deriv ?_
  simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : m + n + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he2)
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hb10 hb20
    grind
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hb10 hb20
    grind

theorem rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_real : rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  show rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerateCopy.HoldsOffAllCuts .real
  exact rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerateCopy_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_complex : rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  show rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerateCopy.HoldsOffAllCuts .complex
  exact rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormNondegenerateCopy_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end

end OSR.Rubi
