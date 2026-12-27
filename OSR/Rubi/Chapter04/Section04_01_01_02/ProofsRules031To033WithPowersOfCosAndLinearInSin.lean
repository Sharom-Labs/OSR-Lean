module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Toolkit.Sine
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Syntax
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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
open OSR OSR.Toolkit

theorem rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate.Holds .real := by
  show rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerateCopy.Holds .real
  exact rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents_second_proof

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

theorem rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  show rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerateCopy.HoldsOffAllCuts .real
  exact rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerateCopy_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  show rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerateCopy.HoldsOffAllCuts .complex
  exact rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReductionNondegenerateCopy_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end

end OSR.Rubi
