module

public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Sine
public import OSR.Toolkit.TrigonometricRadicands
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.SubstitutionInIntegralSums
import OSR.Toolkit.Syntax
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section04_01_06.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings

def rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "g", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b")))) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .gt (.int 0) (.var "p")]
  priority := 13010
  description := "RUBI 4.1.1.2 #33"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:33" "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#33"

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
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents_second_proof : rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate.conditions rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate.body rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate.result rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfOfSum rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate.result) (rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  have u0 : FieldInterpretation.real.toInt? ((env "p" + 1)) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u1 : FieldInterpretation.real.toInt? (((env "p" + 1) + (-1))) = some p :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : FieldInterpretation.real.toInt? ((env "m" + 1)) = some (m + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u3 : FieldInterpretation.real.toInt? (((env "m" + 1) + (-1))) = some m :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u4 : FieldInterpretation.real.toInt? ((env "p" + 2)) = some (p + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have intNeg3 : FieldInterpretation.real.toInt? (-3 : ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0 : ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1 : ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2 : ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3 : ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4 : ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have g2 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b")))) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have cg := hcs (.gt (.int 0) (.var "p")) (by simp [rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real] at cg
  have hpneg : p < 0 := by rw [ep] at cg; exact_mod_cast cg
  have hdom := hF.self_of_nhds
  trigSimp [rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domm : m < 0 → ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okm : ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (domm h); exact Or.inr (by omega)
  have domp : p < 0 → ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okp : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ p := by by_cases h : p<0; exact Or.inl (domp h); exact Or.inr (by omega)
  have negm9 : m < 0 → ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm9 : ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (negm9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm9 posm9
  have negm10 : (m + 1) < 0 → ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm10 : ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ (m + 1) := by
    by_cases h : (m + 1) < 0
    · exact Or.inl (negm10 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm10 posm10
  have negp10 : (p + 1) < 0 → ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domp
  have posp10 : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (p + 1) := by
    by_cases h : (p + 1) < 0
    · exact Or.inl (negp10 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negp10 posp10
  have negp11 : (p + 2) < 0 → ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domp
  have posp11 : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (p + 2) := by
    by_cases h : (p + 2) < 0
    · exact Or.inl (negp11 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negp11 posp11
  have hcos : FieldInterpretation.real.cos (env "e"+env "f"*t) ≠ 0 := (mul_ne_zero_iff.mp (domp hpneg)).2
  have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
  have hsin : 1 + -FieldInterpretation.real.sin (env "e"+env "f"*t) ≠ 0 := by
    change Real.cos (env "e"+env "f"*t) ≠ 0 at hcos
    change 1 + -Real.sin (env "e"+env "f"*t) ≠ 0
    intro hz
    apply hcos
    nlinarith
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, derivativeExpr]
    have trig : (FieldInterpretation.real.sin ((env "e" + (env "f" * t))))^2 + (FieldInterpretation.real.cos ((env "e" + (env "f" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have stepm9 : ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^(m + 1) = ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^m*((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) := by
      have ix : m + 1 = (m + 1) := by omega
      have ok : ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ m + 1 ≠ 0 := by
        nextPower okm
      simpa only [ix] using zpow_succ_eq_zpow_mul_self ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) m ok
    have stepp9 : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t)))))^(p + 1) = ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t)))))^p*((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) := by
      have ix : p + 1 = (p + 1) := by omega
      have ok : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ p + 1 ≠ 0 := by
        nextPower okp
      simpa only [ix] using zpow_succ_eq_zpow_mul_self ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) p ok
    have stepp10 : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t)))))^(p + 2) = ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t)))))^(p + 1)*((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) := by
      have ix : (p + 1) + 1 = (p + 2) := by omega
      have ok : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ (p + 1) + 1 ≠ 0 := by
        nextPower okp
      simpa only [ix] using zpow_succ_eq_zpow_mul_self ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) (p + 1) ok
    simp only [stepm9] at *
    simp only [stepp10] at *
    simp only [stepp9] at *
    generalize ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^m = M9 at ⊢
    generalize ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t)))))^p = P9 at ⊢
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "m") (.var "p"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.var "p")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "m") (.var "p")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "g", "p", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .add (.var "m") (.var "p")) (.int 0),
    .or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.var "m")),
    .or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m")),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "m") (.var "p"))) (.int 0)]
  priority := 18638
  description := "RUBI 4.1.1.2 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:26" "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#26"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.conditions rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.body
    rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.result rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate])
  have hn0v : (env "a") ^ 2 + -(env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate])
  have hn2 : env "m" + env "p" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.var "m") (.var "p")) (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate])
  have hc5 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "m") (.var "p"))) (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate])
  have hn5_0 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc5
  have hn5_1 : env "g" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc5
  have hn5_2 : env "m" + env "p" ≠ 0 := by
    have h := hc5
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hb1 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate])
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) ∧
          (k < 0 → (env "g" * Real.cos ((env "e" + (env "f" * w)))) ≠ 0) := by
    intro w h
    simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkk, emmm2, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, emk1,
        Toolkit.intValue_real_neg_one] at h hn0 hn2 hn5_0 hn5_1 hn5_2 ⊢
    try tauto
  · simp only [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (k) *
        ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 2)) *
        ((((env "b") ^ 2 * (env "m" + (-1))) + ((env "a") ^ 2 * (env "m" + env "p"))) +
        (((env "a" * env "b") * (((2 * env "m") + env "p") + (-1))) *
        Real.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkk, emmm2, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.result) =
            fun w => (((((-1) * env "b") *
            ((env "g" * Real.cos ((env "e" + (env "f" * w))))) ^ (k + 1)) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m - 1)) *
            (((env "f" * env "g") * (env "m" + env "p")))⁻¹) + (1 * ((env "m" + env "p"))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, emk1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.body =
        ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (k) *
        ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) := by
      simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkk]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "g" * Real.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (((-1) * env "b"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k +
        1) _ (hdzk (k +
        1) (by omega))) ((hasDerivAt_const t (env "g")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m - 1) _ (hdzm (m - 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "f" * env "g") * (env "m" + env "p")))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, add_sub_cancel_right, show m - 1 - 1 =
        m - 2 by ring]
    have hn2c : ((m : ℤ) : ℝ) + ((k : ℤ) : ℝ) ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn2
    have hn5_2c : ((m : ℤ) : ℝ) + ((k : ℤ) : ℝ) ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn5_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 2 :=
            by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 4 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) = Pm
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "b"^2*Pm*((m : ℤ) : ℝ) + env "b"^2*Pm) * hP
      · have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 2 :=
          by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 4 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        have hdmk : (env "g" * Real.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ k =
            ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "g" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (k + 1) =
            ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "g" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (k + 2) =
            ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "g" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) = Pm
        generalize ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-C*env "b"^2*env "f"*env "g"*Pk*Pm*((m : ℤ) : ℝ) +
            C*env "b"^2*env "f"*env "g"*Pk*Pm) * hP

set_option maxHeartbeats 1000000 in
theorem rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.conditions rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.body
    rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.result rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate])
  have hn0v : (env "a") ^ 2 + -(env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate])
  have hn2 : env "m" + env "p" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.var "m") (.var "p")) (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate])
  have hc5 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "m") (.var "p"))) (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate])
  have hn5_0 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc5
  have hn5_1 : env "g" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc5
  have hn5_2 : env "m" + env "p" ≠ 0 := by
    have h := hc5
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h
  have hb1 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) ∧
          (k < 0 → (env "g" * Complex.cos ((env "e" + (env "f" * w)))) ≠ 0) := by
    intro w h
    simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkk, emmm2, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1, emk1,
        Toolkit.intValue_complex_neg_one] at h hn0 hn2 hn5_0 hn5_1 hn5_2 ⊢
    try tauto
  · simp only [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k) *
        ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 2)) *
        ((((env "b") ^ 2 * (env "m" + (-1))) + ((env "a") ^ 2 * (env "m" + env "p"))) +
        (((env "a" * env "b") * (((2 * env "m") + env "p") + (-1))) *
        Complex.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkk, emmm2, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.result) =
            fun w => (((((-1) * env "b") *
            ((env "g" * Complex.cos ((env "e" + (env "f" * w))))) ^ (k + 1)) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m - 1)) *
            (((env "f" * env "g") * (env "m" + env "p")))⁻¹) + (1 * ((env "m" + env "p"))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1, emk1, Toolkit.intValue_complex_neg_one,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.body =
        ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k) *
        ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) := by
      simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate, eval, FieldInterpretation.complex, hkm, hkk]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "g" * Complex.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (((-1) * env "b"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k +
        1) _ (hdzk (k +
        1) (by omega))) ((hasDerivAt_const t (env "g")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m - 1) _ (hdzm (m - 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "f" * env "g") * (env "m" + env "p")))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, add_sub_cancel_right, show m - 1 - 1 =
        m - 2 by ring]
    have hn2c : ((m : ℤ) : ℂ) + ((k : ℤ) : ℂ) ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn2
    have hn5_2c : ((m : ℤ) : ℂ) + ((k : ℤ) : ℂ) ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn5_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m -
            2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 4 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) = Pm
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        have hden : ((m : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
        rw [div_eq_iff hden]
        linear_combination (-env "b"^2*Pm*((m : ℤ) : ℂ) + env "b"^2*Pm) * hP
      · have hdmm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m -
          2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 4 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        have hdmk : (env "g" * Complex.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ k =
            ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k + 1) =
            ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k + 2) =
            ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 2) = Pm
        generalize ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-C*env "b"^2*env "f"*env "g"*Pk*Pm*((m : ℤ) : ℂ) +
            C*env "b"^2*env "f"*env "g"*Pk*Pm) * hP

end

section
open OSR OSR.Toolkit

theorem rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate.Holds .real := by
  show rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerateCopy.Holds .real
  exact rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents_second_proof

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus

/-- `rubi4112r28` with the condition `f ≠ 0`. -/
def rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate : CalculusRule :=
  { rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReduction with
    id := rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.2 #28: raising `m` by 1. -/
theorem rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate.body
        rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate.result
      rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate, rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hi1, hi2, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents
  .real :=
  rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `rubi4112r29` with the conditions `b ≠ 0` and `f ≠ 0`. -/
def rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionNondegenerate : CalculusRule :=
  { rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReduction with
    id := rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "p") (.int 1),
    .ne (.app2 .add (.var "m") (.var "p")) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "b") (.int 0), .ne
      (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.2 #29: lowering `p` by 2. -/
theorem rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionNondegenerate.body
        rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionNondegenerate.result
      rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionNondegenerate, rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hn2, hi1, hi2, hn3, hn4⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hd3.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + (-1)) = P.pow (g * I.cos (e + f * t)) p /
    (g * I.cos (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (g * I.cos (e + f * t)) (p + (-2)) = P.pow (g * I.cos (e + f * t)) p /
    (g * I.cos (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + (-1)) = W2 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + (-2)) = W3 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W4 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + p = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4112r30` with the condition `f ≠ 0`. -/
def rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionNondegenerate : CalculusRule :=
  { rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReduction with
    id := rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.2 #30: raising `p` by 2. -/
theorem rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionNondegenerate.body
        rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionNondegenerate.result
      rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionNondegenerate, rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hi1, hi2, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  have hg3 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hd3.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg).const_add _)).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (g * I.cos (e + f * t)) (p + 2) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + 1) = W2 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + 2) = W3 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W4 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.2 #26: lowering `m` by 2. -/
theorem rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.body
      rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.result rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, hn2, -, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hb2m.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + p = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hb10 hb20
  grind

theorem rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.1.2 #33: raising `p` by 2. -/
theorem rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerateCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerateCopy.conditions
      rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerateCopy.body
      rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerateCopy.result rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerateCopy.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerateCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, -⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬g ^ 2 = 0 := by grind
  have hq (x : 𝕜) (h : P.powDefined (g * I.cos (e + f * x)) p) :
      ¬1 + -I.sin (e + f * x) = 0 := by
    have h1 := right_ne_zero_of_mul (K.ne_zero _ _ h)
    have h2 := trig.2.2 (e + f * x)
    clear hb1 hb2 hb10 hb20
    grind
  have hr : ∀ᶠ x in 𝓝 t, ¬1 + -I.sin (e + f * x) = 0 ∨
      P.powDefined (1 + -I.sin (e + f * x)) (-1) := hb1.mono fun x h => Or.inl (hq x h)
  have hq0 := hq t hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb2p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_one _ hb20, K.pow_add_two _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw9 : 1 + -sn = w9 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : a + -b = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
  subst hw9
  clear hq hq0
  grind

theorem rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real := by
  show rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerateCopy.HoldsForAllExponents .real
  exact rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerateCopy_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex := by
  show rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerateCopy.HoldsForAllExponents .complex
  exact rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerateCopy_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction.conditions rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction.body rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction.result rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨H1, Ho1, Ho2, ⟨k1, hi1⟩, ⟨k2, hi2⟩, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : p = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (k2 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (g * I.cos (e + f * x)) ((k2 : 𝕜) / 2) * (g * I.cos (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := (k2 : 𝕜) / 2 + -1 * 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) ((k2 : 𝕜) / 2) * ((g * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := g * I.cos (e + f * x)) (e := (k2 : 𝕜) / 2 + -1 * 2) (r := P.pow
      (g * I.cos (e + f * x)) ((k2 : 𝕜) / 2) * ((g * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * f * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show b * f * ((k1 : 𝕜) / 2 + 1) = (1 / 2) * b * f * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H3)) (hn1)
  have hn3 : b * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show b * ((k1 : 𝕜) / 2 + 1) = (1 / 2) * b * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination g * h)
  have hn5 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) ((k2 : 𝕜) / 2) = X3 at *
  generalize P.pow (a + b * X2) ((k1 : 𝕜) / 2) = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction_holds_complex_integer_exponents : rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "m") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction, rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h1 := h (.ne (.app2 .add (.var "m") (.var "p")) (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h2 := h (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.var "m"))) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h3 := h (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m"))) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h4 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "m") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction, rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h1 := h (.ne (.app2 .add (.var "m") (.var "p")) (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h2 := h (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.var "m"))) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h3 := h (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m"))) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h4 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "m") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction, rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h1 := h (.ne (.app2 .add (.var "m") (.var "p")) (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h2 := h (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.var "m"))) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h3 := h (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m"))) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h4 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction_holds_real_integer_exponents : rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "m") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction, rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h1 := h (.ne (.app2 .add (.var "m") (.var "p")) (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h2 := h (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.var "m"))) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h3 := h (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m"))) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h4 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReduction, rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReduction, rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReduction, rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReduction, rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_02Rule029CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReduction, rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReduction, rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_02Rule030CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real

section

set_option linter.unusedSimpArgs false

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.IntegrationFindings OSR.Rubi.Stated.Common Filter Topology

/-- RUBI 4.1.1.2 #38, where a - b sin(e + f x) is not 0 -/
def rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate : CalculusRule where
  id := "integration.rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:38"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g")) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "g")) (.pow (.var "f") (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .add (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .add (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))),
    ("I3", (.app2 .mul (.app2 .root (.var "x") (.int 2)) (.pow (.app2 .add (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I3", (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["g", "e", "f", "a", "b"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  priority := 203904
  description := "RUBI 4.1.1.2 #38, where a - b sin(e + f x) is not 0"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:38" "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#38"

/-- The heads `rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.heads : List HeadSemantics := []

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.conditions rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.body rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.excluded := by
  intro env hcs t _ e he
  have hc := L.allConditionsHold_of_conditions_with_heads hcs
  slope_values [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate] at hc
  obtain rfl := List.mem_singleton.1 he
  refine (L.fn.eventually_add_mul_sin_linear_ne_zero (env "a") (env "e") (b := -1 * env "b") (f := env "f") (mul_ne_zero (by norm_num) (by tauto)) (by tauto) t).mono fun v hv => ?_
  exact ⟨by simp [DefinedWithPowers], by simpa [evalWithPowers, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate] using hv⟩

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (T : TrigLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.conditions (undefinedAtZerosOf rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.body rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.excluded) rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.result rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.integrals rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.substs := by
  refine L.substitution_third (by rfl) (by decide) (by rfl) (by decide) (by rfl) (by decide) (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate, undefinedAtZerosOf, List.foldr_cons, List.foldr_nil, List.foldl_cons, List.foldl_nil] at hF hN ⊢
  slope_values [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨-, g0, f0, -, b0, rq, q0⟩ := hc
  obtain ⟨⟨rG, B0⟩, C0⟩ := hF
  have q := L.fn.sq (e + f * x)
  have V0 : g * I.cos (e + f * x) ≠ 0 := by
    have := T.cos_factor_ne_zero (a := 0) (b := g) (c := e) (d := f) (t := x) (hN.mono fun v hv => by rw [zero_add]; exact hv.1.1)
      (by simpa using g0) (.inl f0)
    rwa [zero_add] at this
  have RG := L.root_sq _ rG
  have G0 := L.root_ne_zero rG V0
  have Rq := L.root_sq _ rq
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hP : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) = -((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x))) := by
    linear_combination Rq - b ^ 2 * q
  have P0 : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) ≠ 0 := hP ▸ neg_ne_zero.2 (mul_ne_zero B0 C0)
  have X0 := left_ne_zero_of_mul P0
  have Y0 := right_ne_zero_of_mul P0
  have h3 : g ^ 2 * (a ^ 2 + -1 * b ^ 2) + b ^ 2 * (g * I.cos (e + f * x)) ^ 2 = g ^ 2 * ((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x))) := by
    linear_combination g ^ 2 * b ^ 2 * q
  have Z0 : g ^ 2 * ((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x))) ≠ 0 := mul_ne_zero (pow_ne_zero 2 g0) (mul_ne_zero B0 C0)
  have hi : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹ = -((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)))⁻¹ := by rw [← mul_inv, hP, inv_neg]
  have hk : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ - ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹ = 2 * b * I.cos (e + f * x) * ((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)))⁻¹ := by
    have : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ - ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹ = (((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) - ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))) * (((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹) := by
      generalize ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) = X at *
      generalize ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) = Y at *
      field_simp
    rw [this, hi]
    ring
  rw [h3]
  refine ⟨a * g * (2 * b)⁻¹, -1 * a * g * (2 * b)⁻¹, b * g * f⁻¹,
    ⟨⟨⟨rG, rq⟩, mul_ne_zero G0 X0⟩, V0⟩, ⟨⟨⟨rG, rq⟩, mul_ne_zero G0 Y0⟩, V0⟩, ⟨⟨rG, Z0⟩, V0⟩, ?_, fun _ _ _ => ⟨⟨⟨mul_ne_zero h2 b0, mul_ne_zero h2 b0⟩, f0⟩, rfl⟩⟩
  have e1 : a * g * (2 * b)⁻¹ * (1 * ((I.root (g * I.cos (e + f * x)) 2) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)))⁻¹) + -1 * a * g * (2 * b)⁻¹ * (1 * ((I.root (g * I.cos (e + f * x)) 2) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)))⁻¹) =
      a * g * (2 * b)⁻¹ * (I.root (g * I.cos (e + f * x)) 2)⁻¹ * (((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ - ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹) := by
    rw [mul_inv (I.root (g * I.cos (e + f * x)) 2), mul_inv (I.root (g * I.cos (e + f * x)) 2)]
    ring
  rw [e1, hk]
  simp only [zero_mul, zero_div, add_zero]
  generalize (I.root (-1 * a ^ 2 + b ^ 2) 2) = r at *
  generalize (I.root (g * I.cos (e + f * x)) 2) = G at *
  generalize I.sin (e + f * x) = s at *
  generalize I.cos (e + f * x) = c at *
  have C1 : a - b * s ≠ 0 := fun h => C0 (by linear_combination h)
  rw [show a + -1 * b * s = a - b * s by ring]
  linear_combination (norm := (field_simp; ring)) a * (G * ((a + b * s) * (a - b * s)))⁻¹ * RG

/-- Instance over both fields: `a = g = f = 1`, `b = 2`, and `e = 0`, near `x = 0`. -/
theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.heads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.heads], fun E _ => ⟨rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.heads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.heads], fun E _ => ⟨rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigLawsNearPoint.complexWithHeads E)⟩⟩

/-- RUBI 4.1.1.2 #39, where a - b sin(e + f x) is not 0 -/
def rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate : CalculusRule where
  id := "integration.rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:39"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2))) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "g")) (.pow (.var "f") (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .add (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .add (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))),
    ("I3", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.var "x") (.int 2)) (.app2 .add (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2))))) (.int (-1)))))]
  substs := [("I3", (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["g", "e", "f", "a", "b"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  priority := 203905
  description := "RUBI 4.1.1.2 #39, where a - b sin(e + f x) is not 0"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:39" "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#39"

/-- The heads `rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.heads : List HeadSemantics := []

theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.conditions rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.body rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.excluded := by
  intro env hcs t _ e he
  have hc := L.allConditionsHold_of_conditions_with_heads hcs
  slope_values [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate] at hc
  obtain rfl := List.mem_singleton.1 he
  refine (L.fn.eventually_add_mul_sin_linear_ne_zero (env "a") (env "e") (b := -1 * env "b") (f := env "f") (mul_ne_zero (by norm_num) (by tauto)) (by tauto) t).mono fun v hv => ?_
  exact ⟨by simp [DefinedWithPowers], by simpa [evalWithPowers, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate] using hv⟩

theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (T : TrigLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.conditions (undefinedAtZerosOf rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.body rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.excluded) rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.result rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.integrals rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.substs := by
  refine L.substitution_third (by rfl) (by decide) (by rfl) (by decide) (by rfl) (by decide) (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate, undefinedAtZerosOf, List.foldr_cons, List.foldr_nil, List.foldl_cons, List.foldl_nil] at hF hN ⊢
  slope_values [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨-, g0, f0, -, b0, rq, q0⟩ := hc
  obtain ⟨⟨rG, hB⟩, C0⟩ := hF
  have B0 := right_ne_zero_of_mul hB
  have q := L.fn.sq (e + f * x)
  have V0 : g * I.cos (e + f * x) ≠ 0 := by
    have := T.cos_factor_ne_zero (a := 0) (b := g) (c := e) (d := f) (t := x) (hN.mono fun v hv => by rw [zero_add]; exact hv.1.1)
      (by simpa using g0) (.inl f0)
    rwa [zero_add] at this
  have RG := L.root_sq _ rG
  have G0 := L.root_ne_zero rG V0
  have Rq := L.root_sq _ rq
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hP : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) = -((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x))) := by
    linear_combination Rq - b ^ 2 * q
  have P0 : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) ≠ 0 := hP ▸ neg_ne_zero.2 (mul_ne_zero B0 C0)
  have X0 := left_ne_zero_of_mul P0
  have Y0 := right_ne_zero_of_mul P0
  have h3 : g ^ 2 * (a ^ 2 + -1 * b ^ 2) + b ^ 2 * (g * I.cos (e + f * x)) ^ 2 = g ^ 2 * ((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x))) := by
    linear_combination g ^ 2 * b ^ 2 * q
  have Z0 : g ^ 2 * ((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x))) ≠ 0 := mul_ne_zero (pow_ne_zero 2 g0) (mul_ne_zero B0 C0)
  have hi : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹ = -((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)))⁻¹ := by rw [← mul_inv, hP, inv_neg]
  have hk : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ + ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹ = -(2 * (I.root (-1 * a ^ 2 + b ^ 2) 2)) * ((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)))⁻¹ := by
    have : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ + ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹ = (((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) + ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))) * (((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹) := by
      generalize ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) = X at *
      generalize ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) = Y at *
      field_simp
      ring
    rw [this, hi]
    ring
  rw [h3]
  refine ⟨-1 * a * (2 * (I.root (-1 * a ^ 2 + b ^ 2) 2))⁻¹, -1 * a * (2 * (I.root (-1 * a ^ 2 + b ^ 2) 2))⁻¹, b * g * f⁻¹,
    ⟨⟨⟨rG, rq⟩, mul_ne_zero G0 X0⟩, V0⟩, ⟨⟨⟨rG, rq⟩, mul_ne_zero G0 Y0⟩, V0⟩, ⟨⟨rG, mul_ne_zero G0 Z0⟩, V0⟩, ?_, fun _ _ _ => ⟨⟨⟨⟨rq, mul_ne_zero h2 q0⟩, rq, mul_ne_zero h2 q0⟩, f0⟩, rfl⟩⟩
  have e1 : -1 * a * (2 * (I.root (-1 * a ^ 2 + b ^ 2) 2))⁻¹ * (1 * ((I.root (g * I.cos (e + f * x)) 2) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)))⁻¹) + -1 * a * (2 * (I.root (-1 * a ^ 2 + b ^ 2) 2))⁻¹ * (1 * ((I.root (g * I.cos (e + f * x)) 2) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)))⁻¹) =
      -1 * a * (2 * (I.root (-1 * a ^ 2 + b ^ 2) 2))⁻¹ * (I.root (g * I.cos (e + f * x)) 2)⁻¹ * (((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ + ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹) := by
    rw [mul_inv (I.root (g * I.cos (e + f * x)) 2), mul_inv (I.root (g * I.cos (e + f * x)) 2)]
    ring
  rw [e1, hk]
  simp only [zero_mul, zero_div, add_zero]
  generalize (I.root (-1 * a ^ 2 + b ^ 2) 2) = r at *
  generalize (I.root (g * I.cos (e + f * x)) 2) = G at *
  generalize I.sin (e + f * x) = s at *
  generalize I.cos (e + f * x) = c at *
  have C1 : a - b * s ≠ 0 := fun h => C0 (by linear_combination h)
  rw [show a + -1 * b * s = a - b * s by ring]
  field_simp
  ring

/-- Instance over both fields: `a = g = f = 1`, `b = 2`, and `e = 0`, near `x = 0`. -/
theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.heads rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.heads], fun E _ => ⟨rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.heads rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.heads], fun E _ => ⟨rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigLawsNearPoint.complexWithHeads E)⟩⟩

end OSR.Rubi

end
