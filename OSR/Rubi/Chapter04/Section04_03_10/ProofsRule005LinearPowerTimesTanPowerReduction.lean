module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules005To028
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Syntax
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["b", "c", "d", "e", "f", "m", "n"]
  conditions := [.gt (.var "n") (.int 1),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 12918
  description := "RUBI 4.3.10 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:5" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#5"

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
theorem rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.conditions rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.body rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.result rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.integrals
  refine two_integral_reduction_holds_on_open DerivativeLaws.real _ (leftSummandOrSelfOfSum (leftSummandOrSelfOfSum rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.result)) (rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.integrals[0]!.2) (rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.integrals[1]!.2) (leftFactorOfLastSummandOrOne (leftSummandOrSelfOfSum rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.result)) (leftFactorOfLastSummandOrOne rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have u0 : FieldInterpretation.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : FieldInterpretation.real.toInt? ((env "n" + -1)) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u2 : FieldInterpretation.real.toInt? (((env "n" + -1) + (-1))) = some (n - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u3 : FieldInterpretation.real.toInt? ((env "m" + -1)) = some (m - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u4 : FieldInterpretation.real.toInt? ((env "n" + -2)) = some (n - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have intNeg3 : FieldInterpretation.real.toInt? (-3 : ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0 : ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1 : ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2 : ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3 : ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4 : ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.gt (.var "n") (.int 1)) (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have G0 : (1 : ℤ) < n := by
    change (1 : ℝ) < env "n" at g0
    rw [en] at g0
    exact_mod_cast g0
  have g1 := hcs (.gt (.var "m") (.int 0)) (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have G1 : (0 : ℤ) < m := by
    change (0 : ℝ) < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have g2 := hcs (.ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)) (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have hdom := hF.self_of_nhds
  trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domm : m < 0 → ((env "c" + (env "d" * t))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okm : ((env "c" + (env "d" * t))) ≠ 0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (domm h); exact Or.inr (by omega)
  have domn : n < 0 → ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okn : ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (domn h); exact Or.inr (by omega)
  have negm8 : (m - 1) < 0 → ((env "c" + (env "d" * t))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm8 : ((env "c" + (env "d" * t))) ≠ 0 ∨ 0 ≤ (m - 1) := by
    by_cases h : (m - 1) < 0
    · exact Or.inl (negm8 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm8 posm8
  have negm9 : m < 0 → ((env "c" + (env "d" * t))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm9 : ((env "c" + (env "d" * t))) ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (negm9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm9 posm9
  have negn7 : (n - 2) < 0 → ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domn
  have posn7 : ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (n - 2) := by
    by_cases h : (n - 2) < 0
    · exact Or.inl (negn7 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negn7 posn7
  have negn8 : (n - 1) < 0 → ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domn
  have posn8 : ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (n - 1) := by
    by_cases h : (n - 1) < 0
    · exact Or.inl (negn8 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negn8 posn8
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, derivativeExpr]
    have trig : (FieldInterpretation.real.sin ((env "e" + (env "f" * t))))^2 + (FieldInterpretation.real.cos ((env "e" + (env "f" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have hc : FieldInterpretation.real.cos ((env "e" + (env "f" * t))) ≠ 0 := by assumption
    have sec : (FieldInterpretation.real.cos ((env "e" + (env "f" * t)))^2)⁻¹ = 1+(FieldInterpretation.real.tan ((env "e" + (env "f" * t))))^2 := by
      rw [← one_div]
      apply (div_eq_iff (pow_ne_zero 2 hc)).mpr
      exact (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
    simp only [sec]
    have stepm8 : ((env "c" + (env "d" * t)))^m = ((env "c" + (env "d" * t)))^(m - 1)*((env "c" + (env "d" * t))) := by
      have ix : (m - 1) + 1 = m := by omega
      have ok : ((env "c" + (env "d" * t))) ≠ 0 ∨ (m - 1) + 1 ≠ 0 := by
        nextPower okm
      simpa only [ix] using zpow_succ_eq_zpow_mul_self ((env "c" + (env "d" * t))) (m - 1) ok
    have stepn7 : ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t)))))^(n - 1) = ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t)))))^(n - 2)*((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) := by
      have ix : (n - 2) + 1 = (n - 1) := by omega
      have ok : ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) ≠ 0 ∨ (n - 2) + 1 ≠ 0 := by
        nextPower okn
      simpa only [ix] using zpow_succ_eq_zpow_mul_self ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) (n - 2) ok
    have stepn8 : ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t)))))^n = ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t)))))^(n - 1)*((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) := by
      have ix : (n - 1) + 1 = n := by omega
      have ok : ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) ≠ 0 ∨ (n - 1) + 1 ≠ 0 := by
        nextPower okn
      simpa only [ix] using zpow_succ_eq_zpow_mul_self ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) (n - 1) ok
    simp only [stepm8] at *
    simp only [stepn8] at *
    simp only [stepn7] at *
    generalize ((env "c" + (env "d" * t)))^(m - 1) = M8 at ⊢
    generalize ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t)))))^(n - 2) = N7 at ⊢
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.10 #5: splitting into two integrals. -/
theorem rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.conditions
      rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.body
      rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.result rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨-, -, hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb3m := hb3.mono fun x h => K.defined_add_neg_one h
  have hb3n := hb3.mono fun x h => K.defined_add_neg_two h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb2.self_of_nhds
  refine ((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v)) hb3m.self_of_nhds
    (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).add
    ((h2.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb30, K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb30]
  generalize P.pow (b * I.tan (e + f * t)) n = W
  generalize P.pow (c + d * t) m = U
  generalize I.tan (e + f * t) = tn at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz3 : b * tn = z3 at *
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  clear hn1 hn2 hb10 hb30
  grind

theorem rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_real : rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

theorem rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_complex : rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy_holds_complex : rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy, rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy_holds_real : rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy, rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy_holds_real_integer_exponents : rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy, rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_real_integer_exponents
