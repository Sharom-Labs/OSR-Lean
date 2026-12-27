module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules001To074
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Syntax
import OSR.Toolkit.TrinomialSupport
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "p") (.int 2))) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9727
  description := "RUBI 6.1.12 #41"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:41" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#41"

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
theorem rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_real_integer_exponents : rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.conditions rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.body rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.result rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfOfSum rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.result) (rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  have intN3 : FieldInterpretation.real.toInt? (-3:ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : FieldInterpretation.real.toInt? (-2:ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0:ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3:ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4:ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : FieldInterpretation.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u1 : FieldInterpretation.real.toInt? ((env "p" + (1))) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : FieldInterpretation.real.toInt? (((env "p" + (1)) + (-1))) = some p :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u3 : FieldInterpretation.real.toInt? ((env "p" + (2))) = some (p + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u4 : FieldInterpretation.real.toInt? (((env "p" + (2)) + (-1))) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have g0 := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g0
  have hmn : m = 2*n-1 := by
    have hr : (m:ℝ) = 2*n-1 := by rw [← em, ← en]; linarith [g0]
    exact_mod_cast hr
  have g1 := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g1
  have G1 : (p:ℤ) < (-1) := by
    change (env "p":ℝ) < (-1) at g1
    rw [ep] at g1
    exact_mod_cast g1
  have g2 := hc (.ne (.var "p") (.int (-2))) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g2
  have hp2 : p ≠ -2 := by intro heq; rw [ep, heq] at g2; norm_num at g2
  have hgden : env "p" + 2 ≠ 0 := by intro h; apply g2; linarith
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g3
  have hd := hF.self_of_nhds
  trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at hd
  have src0 : m<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → (t)≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : (t)≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have src1 : p<0 → (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S5 : (p + 1)<0 → (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S5 : (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 ∨ 0 ≤ (p + 1) := by by_cases h : (p + 1)<0; exact Or.inl (nd1S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S5 od1S5
  have nd1S6 : (p + 2)<0 → (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S6 : (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 ∨ 0 ≤ (p + 2) := by by_cases h : (p + 2)<0; exact Or.inl (nd1S6 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S6 od1S6
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have sinhDef (x : ℝ) : FieldInterpretation.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : FieldInterpretation.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigSimp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef, derivativeExpr]
    have s0 : (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+1) = (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^p*(FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n)))))) := zpow_succ_eq_zpow_mul_self _ _ (Or.inr (by omega))
    have s1 : (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+2) = (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+1)*(FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n)))))) := by
      simpa only [show p+1+1 = p+2 by omega] using zpow_succ_eq_zpow_mul_self (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n)))))) (p+1) (Or.inr (by omega))
    have hyp : (FieldInterpretation.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^2 - (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^2 = 1 := Real.cosh_sq_sub_sinh_sq _
    simp only [s1,s0,hmn,zpow_two_mul_sub_one_eq_mul] at ⊢
    generalize (FieldInterpretation.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^p = P
    generalize t^(n-1) = T
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.1.12 #41: raising `p` by 2. -/
theorem rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.conditions
      rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.body rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.result
      rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (a + b * P.pow x n)) (p + 2) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (a + b * P.pow x n)) (p + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (a + b * P.pow v n))
    hd2.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp_div
    (f := fun v => I.fn UnaryOperation.sinh (a + b * P.pow v n)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + 1) = P.pow
    (I.fn UnaryOperation.sinh (a + b * P.pow t n)) p * (I.fn UnaryOperation.sinh (a + b * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + 2) = P.pow
    (I.fn UnaryOperation.sinh (a + b * P.pow t n)) p * (I.fn UnaryOperation.sinh (a + b * P.pow t n)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 2 (by push_cast; ring)
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn UnaryOperation.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_real : rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_off_all_cuts : rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_complex : rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction_holds_complex : rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h2 := h (.ne (.var "p") (.int (-2))) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction_holds_real : rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h2 := h (.ne (.var "p") (.int (-2))) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction_holds_real_integer_exponents : rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction, rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h2 := h (.ne (.var "p") (.int (-2))) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate_holds_real_integer_exponents
