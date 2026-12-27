module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
public import OSR.Toolkit.LinearCombination
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_06.Lemmas -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Rubi.Chapter04.Section04_01_06.Lemmas.CosineSineSum
import OSR.Rubi.Chapter04.Section04_01_06.Lemmas.SamplePythagoreanTriple
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Syntax
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "e") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .gt (.var "n") (.int 0),
    .ne (.app2 .mul (.var "e") (.var "n")) (.int 0)]
  priority := 12905
  description := "RUBI 4.1.6 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:2" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#2"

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
theorem rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.conditions rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.body rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.result rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfOfSum rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.result) (rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have u0 : FieldInterpretation.real.toInt? ((env "n" + -1)) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u1 : FieldInterpretation.real.toInt? (((env "n" + -1) + (-1))) = some (n - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have intNeg3 : FieldInterpretation.real.toInt? (-3 : ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0 : ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1 : ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2 : ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3 : ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4 : ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.gt (.var "n") (.int 0)) (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have G1 : (0 : ℤ) < n := by
    change (0 : ℝ) < env "n" at g1
    rw [en] at g1
    exact_mod_cast g1
  have g2 := hcs (.ne (.app2 .mul (.var "e") (.var "n")) (.int 0)) (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have hdom := hF.self_of_nhds
  trigSimp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domn : n < 0 → (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okn : (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (domn h); exact Or.inr (by omega)
  have negn8 : (n - 1) < 0 → (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domn
  have posn8 : (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 ∨ 0 ≤ (n - 1) := by
    by_cases h : (n - 1) < 0
    · exact Or.inl (negn8 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negn8 posn8
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, derivativeExpr]
    have trig : (FieldInterpretation.real.sin ((env "d" + (env "e" * t))))^2 + (FieldInterpretation.real.cos ((env "d" + (env "e" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have weightedn7 := cast_succ_mul_zpow_succ (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t)))))) (n - 2)
    simp only [show (n - 2) + 1 = (n - 1) by omega] at weightedn7
    push_cast at weightedn7
    rw [← en] at weightedn7
    have scaledn7 := zpow_succ_mul_self_eq (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t)))))) (n - 2)
    simp only [show (n - 2) + 1 = (n - 1) by omega] at scaledn7
    have stepn8 : (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t))))))^n = (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t))))))^(n - 1)*(((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t)))))) := by
      have ix : (n - 1) + 1 = n := by omega
      have ok : (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 ∨ (n - 1) + 1 ≠ 0 := by
        nextPower okn
      simpa only [ix] using zpow_succ_eq_zpow_mul_self (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t)))))) (n - 1) ok
    simp only [stepn8] at *
    generalize (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t))))))^(n - 2) = N7 at weightedn7 scaledn7 ⊢
    generalize (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t))))))^(n - 1) = N8 at weightedn7 scaledn7 ⊢
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.6 #2: lowering `n` by 1. -/
theorem rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.conditions
      rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.body rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.result
      rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x))
    (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    (((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v)) hd1.self_of_nhds
    ((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _).fun_add ((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n /
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_real : rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex : rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem Section04_01_06.complex_cos_arccos_three_fifths : Complex.cos (Real.arccos (3 / 5) : ℝ) = 3 / 5 := by
  rw [← Complex.ofReal_cos, real_cos_arccos_three_fifths]; norm_num

theorem Section04_01_06.complex_sin_arccos_three_fifths : Complex.sin (Real.arccos (3 / 5) : ℝ) = 4 / 5 := by
  rw [← Complex.ofReal_sin, real_sin_arccos_three_fifths]; norm_num

/-- counterexample: at a = 5, b = 3, c = 4, d = 0, e = 1, x = arccos(3/5), the integrand is 1/10, but the
result divides by 4 cos x - 3 sin x = 0. -/
theorem rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm_not_holds_real_integer_exponents : ¬ rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm.Holds .real := by
  have h0 : ∀ᶠ v : ℝ in 𝓝 (Real.arccos (3 / 5)), 5 + 3 * Real.cos v + 4 * Real.sin v ≠ 0 :=
    (by fun_prop : ContinuousAt (fun v : ℝ => 5 + 3 * Real.cos v + 4 * Real.sin v) _).eventually_ne
      (by rw [Section04_01_06.real_cos_arccos_three_fifths, Section04_01_06.real_sin_arccos_three_fifths]; norm_num)
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined Section04_01_06.sampleWithPythagoreanTriple (Real.arccos (3 / 5)) ?_ (h0.mono fun v hv => ?_) ?_
  · norm_num [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPythagoreanTriple, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real]
  · simpa [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPythagoreanTriple, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real] using hv
  · norm_num [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPythagoreanTriple, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real, Section04_01_06.real_cos_arccos_three_fifths, Section04_01_06.real_sin_arccos_three_fifths]

/-- counterexample: at a = 5, b = 3, c = 4, d = 0, e = 1, x = arccos(3/5), the integrand is 1/10, but the
result divides by 4 cos x - 3 sin x = 0. -/
theorem rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm_not_holds_complex_integer_exponents : ¬ rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm.Holds .complex := by
  have h0 : ∀ᶠ v : ℂ in 𝓝 ((Real.arccos (3 / 5) : ℝ) : ℂ), 5 + 3 * Complex.cos v + 4 * Complex.sin v ≠ 0 :=
    (by fun_prop : ContinuousAt (fun v : ℂ => 5 + 3 * Complex.cos v + 4 * Complex.sin v) _).eventually_ne
      (by rw [Section04_01_06.complex_cos_arccos_three_fifths, Section04_01_06.complex_sin_arccos_three_fifths]; norm_num)
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined Section04_01_06.sampleWithPythagoreanTriple ((Real.arccos (3 / 5) : ℝ) : ℂ) ?_ (h0.mono fun v hv => ?_) ?_
  · norm_num [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPythagoreanTriple, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex]
  · simpa [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPythagoreanTriple, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv
  · norm_num [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPythagoreanTriple, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex,
      Section04_01_06.complex_cos_arccos_three_fifths, Section04_01_06.complex_sin_arccos_three_fifths, -Complex.ofReal_cos, -Complex.ofReal_sin]

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm` with a change: the zeros of c cos θ - b sin θ are left out (`excluded`). Without it: the
integrand has a value where a = b cos θ + c sin θ, but the result divides by 0 there. -/
def rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate : CalculusRule := {rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm with
  id := rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm.id ++ "Nondegenerate"
  excluded := [(.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]}

/-- The heads `rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate` uses. -/
def rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.heads : List HeadSemantics := []

theorem rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate_excluded_points_isolated (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.conditions rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.body rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.excluded := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  replace hc := L.allConditionsHold_of_conditions hc
  simp only [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm] at hc
  read_rule at hc
  obtain ⟨ha, a0, -, e0, -⟩ := hc
  refine (Section04_01_06.cosine_sub_sine_zeros_isolated (b := env "b") (c := env "c") (d := env "d") L.fn e0 (fun h => pow_ne_zero 2 a0 ?_)).mono fun v hv =>
    ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by simp [TermIsDefined]), by rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; simpa [exprValue] using hv⟩
  linear_combination ha + h

theorem rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate_holds_of_laws (L : InterpretationLaws I P) : AntiderivativeHoldsForAllExponents I P "x" rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.conditions
    (undefinedAtZerosOf rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.body rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.excluded) rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.result := by
  refine antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hc t hF => ?_
  replace hc := L.allConditionsHold_of_conditions hc
  have hF : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.body ∧
      ∀ e ∈ rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.excluded, exprValue I P (Function.update env "x" v) e ≠ 0 :=
    hF.mono fun v hv => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv.1, fun e he => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ (hv.2 e he).2⟩
  simp only [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm, List.mem_singleton, forall_eq] at hc hF
  read_rule at hc hF
  obtain ⟨ha, a0, b0, e0, c0⟩ := hc
  refine L.hasDerivAt_evalWithPowers_of_hasDerivAt (Section04_01_06.hasDerivAt_antiderivative_of_inv_cosine_sine (a := env "a") L.fn e0 c0 (by linear_combination ha) (by simpa using hF.self_of_nhds.1)
    hF.self_of_nhds.2) ?_ (hF.mono fun v hv => ⟨?_, ?_⟩)
  · simp only [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm]; read_rule; simp
  · simp only [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm]; read_rule; exact mul_ne_zero (mul_ne_zero c0 e0) hv.2
  · simp only [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm]; read_rule

theorem rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.heads rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.heads], fun E _ =>
    ⟨rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩⟩

theorem rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.heads rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.heads], fun E _ =>
    ⟨rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩⟩

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction_holds_complex : rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "n")) (.int 0))]
    (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction_holds_real : rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "n")) (.int 0))]
    (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction_holds_real_integer_exponents : rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "n")) (.int 0))]
    (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents
