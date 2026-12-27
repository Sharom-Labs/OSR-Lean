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

/-- integration.rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .mul (.var "a") (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "g", "p", "m"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ge (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1))) (.int 0)]
  priority := 17838
  description := "RUBI 4.1.2.2 #45"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:45" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#45"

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
theorem rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate.conditions rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate.body rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate.result rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfOfSum rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate.result) (rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  have u0 : FieldInterpretation.real.toInt? ((env "p" + 1)) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u1 : FieldInterpretation.real.toInt? (((env "p" + 1) + (-1))) = some p :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : FieldInterpretation.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u3 : FieldInterpretation.real.toInt? ((env "m" + 1)) = some (m + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have intNeg3 : FieldInterpretation.real.toInt? (-3 : ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0 : ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1 : ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2 : ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3 : ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4 : ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.ge (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have G1 : m < 0 := by
    have hb : env "m" ≤ -(2:ℝ)⁻¹ := by rcases g1 with h | h; exact le_of_lt h; exact le_of_eq h.symm
    rw [em] at hb
    exact_mod_cast (show (m:ℝ)<0 by linarith)
  have g2 := hcs (.ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have g3 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1))) (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g3
  have hdom := hF.self_of_nhds
  trigSimp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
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
  have negp9 : p < 0 → ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domp
  have posp9 : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ p := by
    by_cases h : p < 0
    · exact Or.inl (negp9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negp9 posp9
  have negp10 : (p + 1) < 0 → ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domp
  have posp10 : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (p + 1) := by
    by_cases h : (p + 1) < 0
    · exact Or.inl (negp10 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negp10 posp10
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, derivativeExpr]
    have trig : (FieldInterpretation.real.sin ((env "e" + (env "f" * t))))^2 + (FieldInterpretation.real.cos ((env "e" + (env "f" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have stepm8 : ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^m = ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^(m - 1)*((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) := by
      have ix : (m - 1) + 1 = m := by omega
      have ok : ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ (m - 1) + 1 ≠ 0 := by
        nextPower okm
      simpa only [ix] using zpow_succ_eq_zpow_mul_self ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) (m - 1) ok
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
    simp only [stepm9] at *
    simp only [stepm8] at *
    simp only [stepp9] at *
    generalize ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^(m - 1) = M8 at ⊢
    generalize ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t)))))^p = P9 at ⊢
    have hDen : env "m"*2+env "p"+1 ≠ 0 := by rwa [mul_comm (env "m") 2]
    field_simp
    field_simp [hDen]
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

/-- 4.1.2.2 #45: raising `m` by 1. -/
theorem rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate.conditions
      rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate.body
      rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate.result rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, -, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : 2 * m + p + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind

theorem rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_real : rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_complex : rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_off_all_cuts

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy_holds_complex : rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy, rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h1 := h (.ge (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h6 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy_holds_real : rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy, rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h1 := h (.ge (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h6 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy_holds_real_integer_exponents : rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy, rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h1 := h (.ge (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h6 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents
