module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules032To047WithPowersOfCosAndLinearInSin
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To016WithPowersOfCosAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules017To031WithPowersOfCosAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules048To064OfPowerOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules065To081WithPowersOfSinAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules083To095WithPowersOfCosAndLinearInSin
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Syntax
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "p"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.var "p"))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.var "p"))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.var "p"))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "p")) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app2 .add (.var "m") (.var "p")))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "p") (.int 1),
    .ne (.app2 .add (.var "m") (.var "p")) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.var "p"))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0)]
  priority := 13034
  description := "RUBI 4.1.2.2 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:33" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#33"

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
theorem rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.body rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.result rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfOfSum rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.result) (rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  have u0 : FieldInterpretation.real.toInt? ((env "p" + -1)) = some (p - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u1 : FieldInterpretation.real.toInt? (((env "p" + -1) + (-1))) = some (p - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : FieldInterpretation.real.toInt? ((env "m" + 1)) = some (m + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u3 : FieldInterpretation.real.toInt? (((env "m" + 1) + (-1))) = some m :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u4 : FieldInterpretation.real.toInt? ((env "p" + -2)) = some (p - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have intNeg3 : FieldInterpretation.real.toInt? (-3 : ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0 : ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1 : ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2 : ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3 : ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4 : ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.gt (.var "p") (.int 1)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have G1 : (1 : ℤ) < p := by
    change (1 : ℝ) < env "p" at g1
    rw [ep] at g1
    exact_mod_cast g1
  have g2 := hcs (.ne (.app2 .add (.var "m") (.var "p")) (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have g3 := hcs (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g3
  have g5 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.var "p"))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g5
  have hdom := hF.self_of_nhds
  trigSimp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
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
  have negp7 : (p - 2) < 0 → ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domp
  have posp7 : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (p - 2) := by
    by_cases h : (p - 2) < 0
    · exact Or.inl (negp7 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negp7 posp7
  have negp8 : (p - 1) < 0 → ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domp
  have posp8 : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (p - 1) := by
    by_cases h : (p - 1) < 0
    · exact Or.inl (negp8 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negp8 posp8
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, derivativeExpr]
    have trig : (FieldInterpretation.real.sin ((env "e" + (env "f" * t))))^2 + (FieldInterpretation.real.cos ((env "e" + (env "f" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have stepm9 : ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^(m + 1) = ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^m*((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) := by
      have ix : m + 1 = (m + 1) := by omega
      have ok : ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ m + 1 ≠ 0 := by
        nextPower okm
      simpa only [ix] using zpow_succ_eq_zpow_mul_self ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) m ok
    have stepp7 : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t)))))^(p - 1) = ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t)))))^(p - 2)*((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) := by
      have ix : (p - 2) + 1 = (p - 1) := by omega
      have ok : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ (p - 2) + 1 ≠ 0 := by
        nextPower okp
      simpa only [ix] using zpow_succ_eq_zpow_mul_self ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) (p - 2) ok
    have stepp8 : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t)))))^p = ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t)))))^(p - 1)*((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) := by
      have ix : (p - 1) + 1 = p := by omega
      have ok : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ (p - 1) + 1 ≠ 0 := by
        nextPower okp
      simpa only [ix] using zpow_succ_eq_zpow_mul_self ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) (p - 1) ok
    simp only [stepm9] at *
    simp only [stepp8] at *
    simp only [stepp7] at *
    generalize ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^m = M9 at ⊢
    generalize ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t)))))^(p - 2) = P7 at ⊢
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting
  _root_.OSR.Rubi.rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting
  _root_.OSR.Rubi.rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule039CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution
  _root_.OSR.Rubi.rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.2 #33: lowering `p` by 2. -/
theorem rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions
      rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.body
      rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.result rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, hn2, hn3, -, ⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hb1m.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul ((hs.const_mul _).const_add _)).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_two _ hb10]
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
  generalize hw3 : m + p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hg1 hb10 hb20
  grind

theorem rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real : rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_complex : rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_off_all_cuts

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_complex : rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.var "p"))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction, rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h1 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h2 := h (.ne (.app2 .add (.var "m") (.var "p")) (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h3 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h4 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_real : rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.var "p"))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction, rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h1 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h2 := h (.ne (.app2 .add (.var "m") (.var "p")) (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h3 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h4 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_real_integer_exponents : rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.var "p"))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction, rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h1 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h2 := h (.ne (.app2 .add (.var "m") (.var "p")) (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h3 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h4 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real_integer_exponents
