module

public import OSR.Rubi.Chapter06.Section06_01_11.StatedRules001To022
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.General
import OSR.Toolkit.HyperbolicSine
import OSR.Toolkit.Syntax
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.11 (e x)^m (a+b x^n)^p sinh:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 18322
  description := "RUBI 6.1.11 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.11 (e x)^m (a+b x^n)^p sinh:13" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.11 (e x)^m (a+b x^n)^p sinh.m#13"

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
theorem rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.conditions rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.body rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.result rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfOfSum rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.result) (rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  have intN3 : FieldInterpretation.real.toInt? (-3:ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : FieldInterpretation.real.toInt? (-2:ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0:ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3:ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4:ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : FieldInterpretation.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : FieldInterpretation.real.toInt? ((env "p" + (1))) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : FieldInterpretation.real.toInt? (((env "p" + (1)) + (-1))) = some p :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u3 : FieldInterpretation.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have g1 := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at g1
  have hmn : m = n - 1 := by
    have hr : (m:ℝ) = n-1 := by rw [← em, ← en]; linarith [g1]
    exact_mod_cast hr
  have g2 := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at g2
  have G2 : (p:ℤ) < (-1) := by
    change (env "p":ℝ) < (-1) at g2
    rw [ep] at g2
    exact_mod_cast g2
  have g4 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at g4
  have hd := hF.self_of_nhds
  trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at hd
  have src1 : p<0 → ((env "a" + (env "b" * ((t) ^ (n))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S5 : (p + 1)<0 → ((env "a" + (env "b" * ((t) ^ (n)))))≠0 := by
    intro h
    negativeDomain src1
  have od1S5 : ((env "a" + (env "b" * ((t) ^ (n)))))≠0 ∨ 0 ≤ (p + 1) := by by_cases h : (p + 1)<0; exact Or.inl (nd1S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S5 od1S5
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have src3 : m<0 → (env "e") ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd3S4 : m<0 → (env "e")≠0 := by
    intro h
    negativeDomain src3
  have od3S4 : (env "e")≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd3S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd3S4 od3S4
  have sinhDef (x : ℝ) : FieldInterpretation.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : FieldInterpretation.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef, derivativeExpr]
    rw [mul_zpow (env "e") t m, hmn]
    have step : ((env "a" + (env "b" * ((t) ^ (n)))))^(p+1) = ((env "a" + (env "b" * ((t) ^ (n)))))^p*((env "a" + (env "b" * ((t) ^ (n))))) := zpow_succ_eq_zpow_mul_self _ _ (Or.inr (by omega))
    rw [step]
    generalize ((env "a" + (env "b" * ((t) ^ (n)))))^p = P
    generalize (env "e")^(n-1) = E
    generalize t^(n-1) = T
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.11 (e x)^m (a+b x^n)^p sinh:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 18352
  description := "RUBI 6.1.11 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.11 (e x)^m (a+b x^n)^p sinh:14" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.11 (e x)^m (a+b x^n)^p sinh.m#14"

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
theorem rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate.conditions rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate.body rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate.result rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfOfSum rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate.result) (rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  have intN3 : FieldInterpretation.real.toInt? (-3:ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : FieldInterpretation.real.toInt? (-2:ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0:ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3:ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4:ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : FieldInterpretation.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : FieldInterpretation.real.toInt? ((env "p" + (1))) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : FieldInterpretation.real.toInt? (((env "p" + (1)) + (-1))) = some p :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u3 : FieldInterpretation.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have g1 := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at g1
  have hmn : m = n - 1 := by
    have hr : (m:ℝ) = n-1 := by rw [← em, ← en]; linarith [g1]
    exact_mod_cast hr
  have g2 := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at g2
  have G2 : (p:ℤ) < (-1) := by
    change (env "p":ℝ) < (-1) at g2
    rw [ep] at g2
    exact_mod_cast g2
  have g4 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at g4
  have hd := hF.self_of_nhds
  trigSimp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at hd
  have src1 : p<0 → ((env "a" + (env "b" * ((t) ^ (n))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S5 : (p + 1)<0 → ((env "a" + (env "b" * ((t) ^ (n)))))≠0 := by
    intro h
    negativeDomain src1
  have od1S5 : ((env "a" + (env "b" * ((t) ^ (n)))))≠0 ∨ 0 ≤ (p + 1) := by by_cases h : (p + 1)<0; exact Or.inl (nd1S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S5 od1S5
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have src3 : m<0 → (env "e") ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd3S4 : m<0 → (env "e")≠0 := by
    intro h
    negativeDomain src3
  have od3S4 : (env "e")≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd3S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd3S4 od3S4
  have sinhDef (x : ℝ) : FieldInterpretation.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : FieldInterpretation.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigSimp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef, derivativeExpr]
    rw [mul_zpow (env "e") t m, hmn]
    have step : ((env "a" + (env "b" * ((t) ^ (n)))))^(p+1) = ((env "a" + (env "b" * ((t) ^ (n)))))^p*((env "a" + (env "b" * ((t) ^ (n))))) := zpow_succ_eq_zpow_mul_self _ _ (Or.inr (by omega))
    rw [step]
    generalize ((env "a" + (env "b" * ((t) ^ (n)))))^p = P
    generalize (env "e")^(n-1) = E
    generalize t^(n-1) = T
    field_simp
    grobner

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

theorem Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow {K : Type} [Field K] (a b w : K) (n p : ℤ) (hw : w ≠ 0) :
    (a + b * w ^ n) ^ p = w ^ (n * p) * (b + a * (w ^ n)⁻¹) ^ p := by
  rw [Toolkit.add_mul_zpow_eq_zpow_mul a b w n hw, mul_zpow, zpow_mul]

theorem Section06_01_11.reversed_binomial_ne_zero {K : Type} [Field K] (a b w : K) (n : ℤ) (hw : w ≠ 0)
    (h : a + b * w ^ n ≠ 0) : b + a * (w ^ n)⁻¹ ≠ 0 := by
  intro h0; apply h; rw [Toolkit.add_mul_zpow_eq_zpow_mul a b w n hw, h0, mul_zero]

theorem rubi06_01_11Rule007BinomialPowerTimesSinhRewriting_holds_real_integer_exponents : rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.conditions rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.body rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.result rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.real, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2 | (trace_state; sorry)
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn'] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0) | (trace_state; sorry)
    have hA := Section06_01_11.reversed_binomial_ne_zero (env "a") (env "b") w kn hw0
    first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.integrals.map (·.1)) Φ "x" w) rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.result) = Φ "I1" := by
      funext w; simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn'] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0 | (trace_state; sorry)
    simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn']
    first
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0])
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0])
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (trace_state; sorry)

theorem rubi06_01_11Rule007BinomialPowerTimesSinhRewriting_holds_complex_integer_exponents : rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.conditions rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.body rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.result rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.complex, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℂ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2 | (trace_state; sorry)
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn'] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0) | (trace_state; sorry)
    have hA := Section06_01_11.reversed_binomial_ne_zero (env "a") (env "b") w kn hw0
    first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.integrals.map (·.1)) Φ "x" w) rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.result) = Φ "I1" := by
      funext w; simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn'] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0 | (trace_state; sorry)
    simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn']
    first
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0])
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0])
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (trace_state; sorry)

theorem rubi06_01_11Rule008BinomialPowerTimesCoshRewriting_holds_real_integer_exponents : rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.conditions rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.body rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.result rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2 | (trace_state; sorry)
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn'] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0) | (trace_state; sorry)
    have hA := Section06_01_11.reversed_binomial_ne_zero (env "a") (env "b") w kn hw0
    first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.integrals.map (·.1)) Φ "x" w) rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.result) = Φ "I1" := by
      funext w; simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn'] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0 | (trace_state; sorry)
    simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn']
    first
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0])
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0])
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (trace_state; sorry)

theorem rubi06_01_11Rule008BinomialPowerTimesCoshRewriting_holds_complex_integer_exponents : rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.conditions rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.body rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.result rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℂ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2 | (trace_state; sorry)
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn'] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0) | (trace_state; sorry)
    have hA := Section06_01_11.reversed_binomial_ne_zero (env "a") (env "b") w kn hw0
    first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.integrals.map (·.1)) Φ "x" w) rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.result) = Φ "I1" := by
      funext w; simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn'] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0 | (trace_state; sorry)
    simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn']
    first
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0])
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0])
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (trace_state; sorry)

theorem rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting_holds_real_integer_exponents : rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.conditions rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.body rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.result rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.real, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p] at h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hk_m] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2 | (trace_state; sorry)
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hkm : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hmnp : intValue? (env "m" + env "n" * env "p") = some (km + kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkm, hkn, hkp]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0) | (trace_state; sorry)
    have hA := Section06_01_11.reversed_binomial_ne_zero (env "a") (env "b") w kn hw0
    first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.integrals.map (·.1)) Φ "x" w) rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.result) = Φ "I1" := by
      funext w; simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0 | (trace_state; sorry)
    simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp]
    first
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (trace_state; sorry)

theorem rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting_holds_complex_integer_exponents : rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.conditions rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.body rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.result rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.complex, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p] at h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hk_m] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℂ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2 | (trace_state; sorry)
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hkm : env "m" = (km : ℂ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hmnp : intValue? (env "m" + env "n" * env "p") = some (km + kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkm, hkn, hkp]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0) | (trace_state; sorry)
    have hA := Section06_01_11.reversed_binomial_ne_zero (env "a") (env "b") w kn hw0
    first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.integrals.map (·.1)) Φ "x" w) rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.result) = Φ "I1" := by
      funext w; simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0 | (trace_state; sorry)
    simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp]
    first
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (trace_state; sorry)

theorem rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting_holds_real_integer_exponents : rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.conditions rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.body rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.result rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p] at h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hk_m] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2 | (trace_state; sorry)
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hkm : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hmnp : intValue? (env "m" + env "n" * env "p") = some (km + kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkm, hkn, hkp]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0) | (trace_state; sorry)
    have hA := Section06_01_11.reversed_binomial_ne_zero (env "a") (env "b") w kn hw0
    first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.integrals.map (·.1)) Φ "x" w) rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.result) = Φ "I1" := by
      funext w; simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0 | (trace_state; sorry)
    simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp]
    first
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (trace_state; sorry)

theorem rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting_holds_complex_integer_exponents : rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.conditions rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.body rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.result rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p] at h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hk_m] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℂ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2 | (trace_state; sorry)
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hkm : env "m" = (km : ℂ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hmnp : intValue? (env "m" + env "n" * env "p") = some (km + kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkm, hkn, hkp]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0) | (trace_state; sorry)
    have hA := Section06_01_11.reversed_binomial_ne_zero (env "a") (env "b") w kn hw0
    first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.integrals.map (·.1)) Φ "x" w) rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.result) = Φ "I1" := by
      funext w; simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0 | (trace_state; sorry)
    simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp]
    first
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (trace_state; sorry)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.1.11 #19: reversing a binomial with integer exponents. -/
theorem rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.conditions
      rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.body rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.result
      rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨⟨j, hj⟩, -, ⟨k, hk⟩, -⟩ := hcs
  have hj := (I.toInt?_eq _ _).1 hj
  have hk := (I.toInt?_eq _ _).1 hk
  subst hj hk
  have e1 : m + (k : 𝕜) * j = m + ((k * j : ℤ) : 𝕜) := by push_cast; ring
  have e2 : -(k : 𝕜) = ((-k : ℤ) : 𝕜) := by push_cast; ring
  have hB (x : 𝕜) (hx : x ≠ 0) : b + a * x ^ (-k) = (a + b * x ^ k) * (x ^ k)⁻¹ := by
    rw [zpow_neg, add_mul, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero k hx)]
    ring
  rw [e1, e2]
  simp only [K.pow_int] at *
  refine ⟨⟨⟨hb1.mono fun x h => K.shift_defined _ _ _ h,
    hb1.mono fun x h => K.int_defined _ _ (K.ne_zero _ _ h), (hb1.and hb3).mono fun x h =>
      K.int_defined _ _ ?_⟩, hb4⟩, fun Φ h1 => h1.congr_deriv ?_⟩
  · have hx := K.ne_zero _ _ h.1
    rw [hB x hx]
    exact mul_ne_zero (K.ne_zero _ _ h.2) (inv_ne_zero (zpow_ne_zero k hx))
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  rw [hB t ht, K.pow_add_int _ _ _ ht, mul_zpow, inv_zpow, ← zpow_mul]
  field_simp

theorem rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting_holds_real : rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.HoldsForAllExponents .real :=
  rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting_holds_complex : rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.HoldsForAllExponents .complex :=
  rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 6.1.11 #20: reversing a binomial with integer exponents. -/
theorem rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.conditions
      rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.body rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.result
      rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨⟨j, hj⟩, -, ⟨k, hk⟩, -⟩ := hcs
  have hj := (I.toInt?_eq _ _).1 hj
  have hk := (I.toInt?_eq _ _).1 hk
  subst hj hk
  have e1 : m + (k : 𝕜) * j = m + ((k * j : ℤ) : 𝕜) := by push_cast; ring
  have e2 : -(k : 𝕜) = ((-k : ℤ) : 𝕜) := by push_cast; ring
  have hB (x : 𝕜) (hx : x ≠ 0) : b + a * x ^ (-k) = (a + b * x ^ k) * (x ^ k)⁻¹ := by
    rw [zpow_neg, add_mul, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero k hx)]
    ring
  rw [e1, e2]
  simp only [K.pow_int] at *
  refine ⟨⟨⟨hb1.mono fun x h => K.shift_defined _ _ _ h,
    hb1.mono fun x h => K.int_defined _ _ (K.ne_zero _ _ h), (hb1.and hb3).mono fun x h =>
      K.int_defined _ _ ?_⟩, hb4⟩, fun Φ h1 => h1.congr_deriv ?_⟩
  · have hx := K.ne_zero _ _ h.1
    rw [hB x hx]
    exact mul_ne_zero (K.ne_zero _ _ h.2) (inv_ne_zero (zpow_ne_zero k hx))
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  rw [hB t ht, K.pow_add_int _ _ _ ht, mul_zpow, inv_zpow, ← zpow_mul]
  field_simp

theorem rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting_holds_real : rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.HoldsForAllExponents .real :=
  rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting_holds_complex : rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.HoldsForAllExponents .complex :=
  rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #13: raising `p` by 1. -/
theorem rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.conditions
      rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.body rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.result
      rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, he1, hl1, hio1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x m :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; linear_combination (1) * he1)
  have hmi : (∃ k : ℤ, m = k) ∨ I.lt 0 e :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (-1), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk + (1) * he1⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base e t m hmi hb1.self_of_nhds hd2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (c + d * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * P.pow v n) hd1.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t m = P.pow t n * (t)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  have hsc2 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow e m = W3 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz3 : a + b * W4 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_real : rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_complex : rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 6.1.11 #14: raising `p` by 1. -/
theorem rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate.conditions
      rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate.body rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate.result
      rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, he1, hl1, hio1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x m :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; linear_combination (1) * he1)
  have hmi : (∃ k : ℤ, m = k) ∨ I.lt 0 e :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (-1), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk + (1) * he1⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base e t m hmi hb1.self_of_nhds hd2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (c + d * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * P.pow v n) hd1.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t m = P.pow t n * (t)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  have hsc2 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow e m = W3 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz3 : a + b * W4 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate_holds_real : rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate_holds_complex : rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.1.11 #1: rewriting as another integral. -/
theorem rubi06_01_11Rule001BinomialPowerTimesSinhRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule001BinomialPowerTimesSinhRewriting.conditions
      rubi06_01_11Rule001BinomialPowerTimesSinhRewriting.body rubi06_01_11Rule001BinomialPowerTimesSinhRewriting.result
      rubi06_01_11Rule001BinomialPowerTimesSinhRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule001BinomialPowerTimesSinhRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rubi06_01_11Rule001BinomialPowerTimesSinhRewriting_holds_real : rubi06_01_11Rule001BinomialPowerTimesSinhRewriting.HoldsForAllExponents .real :=
  rubi06_01_11Rule001BinomialPowerTimesSinhRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_01_11Rule001BinomialPowerTimesSinhRewriting_holds_complex : rubi06_01_11Rule001BinomialPowerTimesSinhRewriting.HoldsForAllExponents .complex :=
  rubi06_01_11Rule001BinomialPowerTimesSinhRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #2: rewriting as another integral. -/
theorem rubi06_01_11Rule002BinomialPowerTimesCoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule002BinomialPowerTimesCoshRewriting.conditions
      rubi06_01_11Rule002BinomialPowerTimesCoshRewriting.body rubi06_01_11Rule002BinomialPowerTimesCoshRewriting.result
      rubi06_01_11Rule002BinomialPowerTimesCoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule002BinomialPowerTimesCoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rubi06_01_11Rule002BinomialPowerTimesCoshRewriting_holds_real : rubi06_01_11Rule002BinomialPowerTimesCoshRewriting.HoldsForAllExponents .real :=
  rubi06_01_11Rule002BinomialPowerTimesCoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_01_11Rule002BinomialPowerTimesCoshRewriting_holds_complex : rubi06_01_11Rule002BinomialPowerTimesCoshRewriting.HoldsForAllExponents .complex :=
  rubi06_01_11Rule002BinomialPowerTimesCoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #5: rewriting as another integral. -/
theorem rubi06_01_11Rule005BinomialPowerTimesSinhRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule005BinomialPowerTimesSinhRewriting.conditions
      rubi06_01_11Rule005BinomialPowerTimesSinhRewriting.body rubi06_01_11Rule005BinomialPowerTimesSinhRewriting.result
      rubi06_01_11Rule005BinomialPowerTimesSinhRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule005BinomialPowerTimesSinhRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rubi06_01_11Rule005BinomialPowerTimesSinhRewriting_holds_real : rubi06_01_11Rule005BinomialPowerTimesSinhRewriting.HoldsForAllExponents .real :=
  rubi06_01_11Rule005BinomialPowerTimesSinhRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_01_11Rule005BinomialPowerTimesSinhRewriting_holds_complex : rubi06_01_11Rule005BinomialPowerTimesSinhRewriting.HoldsForAllExponents .complex :=
  rubi06_01_11Rule005BinomialPowerTimesSinhRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #6: rewriting as another integral. -/
theorem rubi06_01_11Rule006BinomialPowerTimesCoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule006BinomialPowerTimesCoshRewriting.conditions
      rubi06_01_11Rule006BinomialPowerTimesCoshRewriting.body rubi06_01_11Rule006BinomialPowerTimesCoshRewriting.result
      rubi06_01_11Rule006BinomialPowerTimesCoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule006BinomialPowerTimesCoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rubi06_01_11Rule006BinomialPowerTimesCoshRewriting_holds_real : rubi06_01_11Rule006BinomialPowerTimesCoshRewriting.HoldsForAllExponents .real :=
  rubi06_01_11Rule006BinomialPowerTimesCoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_01_11Rule006BinomialPowerTimesCoshRewriting_holds_complex : rubi06_01_11Rule006BinomialPowerTimesCoshRewriting.HoldsForAllExponents .complex :=
  rubi06_01_11Rule006BinomialPowerTimesCoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #9: rewriting as the same integral. -/
theorem rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated.conditions
      rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated.body rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated.result
      rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated_holds_real : rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated.HoldsForAllExponents .real :=
  rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated_holds_complex : rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated.HoldsForAllExponents .complex :=
  rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #10: rewriting as the same integral. -/
theorem rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated.conditions
      rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated.body rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated.result
      rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated_holds_real : rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated.HoldsForAllExponents .real :=
  rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated_holds_complex : rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated.HoldsForAllExponents .complex :=
  rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #11: rewriting as another integral. -/
theorem rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting.conditions
      rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting.body rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting.result
      rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting_holds_real : rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting.HoldsForAllExponents .real :=
  rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting_holds_complex : rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting.HoldsForAllExponents .complex :=
  rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #12: rewriting as another integral. -/
theorem rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting.conditions
      rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting.body rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting.result
      rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting_holds_real : rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting.HoldsForAllExponents .real :=
  rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting_holds_complex : rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting.HoldsForAllExponents .complex :=
  rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #17: rewriting as another integral. -/
theorem rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting.conditions
      rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting.body rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting.result
      rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hi2, hi3, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow t m = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting_holds_real : rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting.HoldsForAllExponents .real :=
  rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting_holds_complex : rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting.HoldsForAllExponents .complex :=
  rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #18: rewriting as another integral. -/
theorem rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting.conditions
      rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting.body rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting.result
      rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hi2, hi3, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow t m = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting_holds_real : rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting.HoldsForAllExponents .real :=
  rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting_holds_complex : rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting.HoldsForAllExponents .complex :=
  rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #21: rewriting as the same integral. -/
theorem rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated.conditions
      rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated.body rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated.result
      rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated_holds_real : rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated.HoldsForAllExponents .real :=
  rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated_holds_complex : rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated.HoldsForAllExponents .complex :=
  rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #22: rewriting as the same integral. -/
theorem rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated.conditions
      rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated.body rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated.result
      rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated_holds_real : rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated.HoldsForAllExponents .real :=
  rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated_holds_complex : rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated.HoldsForAllExponents .complex :=
  rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_01_11Rule003BinomialPowerTimesSinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule003BinomialPowerTimesSinhReduction.conditions rubi06_01_11Rule003BinomialPowerTimesSinhReduction.body rubi06_01_11Rule003BinomialPowerTimesSinhReduction.result rubi06_01_11Rule003BinomialPowerTimesSinhReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_11Rule003BinomialPowerTimesSinhReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_11Rule003BinomialPowerTimesSinhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, Ho1, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (k2 : 𝕜) + 1) (r := (x ^ k2)⁻¹
      * x) (1 - k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := -1
      * (k2 : 𝕜) + 1 + -1) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := -1
      * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H5 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2
      * b + a) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1
      * (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r := (x ^ k2
      * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩, ⟨hp2.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩,
      ⟨⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩, hn3⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H4))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (X1 * b + a) ^ k1 = X2 at *
  generalize I.fn .sinh (c + d * x) = X3 at *
  generalize I.fn .cosh (c + d * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi06_01_11Rule003BinomialPowerTimesSinhReduction_holds_real : rubi06_01_11Rule003BinomialPowerTimesSinhReduction.HoldsForAllExponents .real := rubi06_01_11Rule003BinomialPowerTimesSinhReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi06_01_11Rule003BinomialPowerTimesSinhReduction_holds_complex : rubi06_01_11Rule003BinomialPowerTimesSinhReduction.HoldsForAllExponents .complex := rubi06_01_11Rule003BinomialPowerTimesSinhReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi06_01_11Rule003BinomialPowerTimesSinhReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule003BinomialPowerTimesSinhReductionListCopy.conditions rubi06_01_11Rule003BinomialPowerTimesSinhReductionListCopy.body
        rubi06_01_11Rule003BinomialPowerTimesSinhReductionListCopy.result rubi06_01_11Rule003BinomialPowerTimesSinhReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_11Rule003BinomialPowerTimesSinhReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_11Rule003BinomialPowerTimesSinhReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, Ho1, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (k2 : 𝕜) + 1) (r := (x ^ k2)⁻¹
      * x) (1 - k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := -1
      * (k2 : 𝕜) + 1 + -1) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := -1
      * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H5 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2
      * b + a) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1
      * (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r := (x ^ k2
      * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩, ⟨hp2.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩,
      ⟨⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩, hn3⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H4))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (X1 * b + a) ^ k1 = X2 at *
  generalize I.fn .sinh (c + d * x) = X3 at *
  generalize I.fn .cosh (c + d * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi06_01_11Rule003BinomialPowerTimesSinhReductionListCopy_holds_real : rubi06_01_11Rule003BinomialPowerTimesSinhReductionListCopy.HoldsForAllExponents .real :=
    rubi06_01_11Rule003BinomialPowerTimesSinhReductionListCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi06_01_11Rule003BinomialPowerTimesSinhReductionListCopy_holds_complex : rubi06_01_11Rule003BinomialPowerTimesSinhReductionListCopy.HoldsForAllExponents .complex :=
    rubi06_01_11Rule003BinomialPowerTimesSinhReductionListCopy_holds_of_laws InterpretationLaws.complex .complex

theorem rubi06_01_11Rule004BinomialPowerTimesCoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule004BinomialPowerTimesCoshReduction.conditions rubi06_01_11Rule004BinomialPowerTimesCoshReduction.body rubi06_01_11Rule004BinomialPowerTimesCoshReduction.result rubi06_01_11Rule004BinomialPowerTimesCoshReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_11Rule004BinomialPowerTimesCoshReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_11Rule004BinomialPowerTimesCoshReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, Ho1, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (k2 : 𝕜) + 1) (r := (x ^ k2)⁻¹
      * x) (1 - k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := -1
      * (k2 : 𝕜) + 1 + -1) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := -1
      * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H5 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2
      * b + a) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1
      * (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r := (x ^ k2
      * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩, ⟨hp2.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩,
      ⟨⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩, hn3⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H4))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (X1 * b + a) ^ k1 = X2 at *
  generalize I.fn .cosh (c + d * x) = X3 at *
  generalize I.fn .sinh (c + d * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi06_01_11Rule004BinomialPowerTimesCoshReduction_holds_real : rubi06_01_11Rule004BinomialPowerTimesCoshReduction.HoldsForAllExponents .real := rubi06_01_11Rule004BinomialPowerTimesCoshReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi06_01_11Rule004BinomialPowerTimesCoshReduction_holds_complex : rubi06_01_11Rule004BinomialPowerTimesCoshReduction.HoldsForAllExponents .complex := rubi06_01_11Rule004BinomialPowerTimesCoshReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi06_01_11Rule004BinomialPowerTimesCoshReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule004BinomialPowerTimesCoshReductionListCopy.conditions rubi06_01_11Rule004BinomialPowerTimesCoshReductionListCopy.body
        rubi06_01_11Rule004BinomialPowerTimesCoshReductionListCopy.result rubi06_01_11Rule004BinomialPowerTimesCoshReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_11Rule004BinomialPowerTimesCoshReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_11Rule004BinomialPowerTimesCoshReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, Ho1, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (k2 : 𝕜) + 1) (r := (x ^ k2)⁻¹
      * x) (1 - k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := -1
      * (k2 : 𝕜) + 1 + -1) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := -1
      * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H5 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2
      * b + a) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1
      * (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r := (x ^ k2
      * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩, ⟨hp2.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩,
      ⟨⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩, hn3⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H4))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (X1 * b + a) ^ k1 = X2 at *
  generalize I.fn .cosh (c + d * x) = X3 at *
  generalize I.fn .sinh (c + d * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi06_01_11Rule004BinomialPowerTimesCoshReductionListCopy_holds_real : rubi06_01_11Rule004BinomialPowerTimesCoshReductionListCopy.HoldsForAllExponents .real :=
    rubi06_01_11Rule004BinomialPowerTimesCoshReductionListCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi06_01_11Rule004BinomialPowerTimesCoshReductionListCopy_holds_complex : rubi06_01_11Rule004BinomialPowerTimesCoshReductionListCopy.HoldsForAllExponents .complex :=
    rubi06_01_11Rule004BinomialPowerTimesCoshReductionListCopy_holds_of_laws InterpretationLaws.complex .complex

theorem rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction.conditions rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction.body rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction.result rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Hg1, -, Ho2, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := hz1
  have hp2 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1) (r := P.pow x m * ((x ^ k2)⁻¹
      * x)) 1 (1 - k2) H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : x ^ (-k2) = (x ^ k2)⁻¹ := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1 + -1) (r := P.pow x m
      * (x ^ k2)⁻¹) 1 (-k2) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜)) (r := P.pow x m * (x ^ k2)⁻¹) 1 (-k2) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H7 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2
      * b + a) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1
      * (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r := (x ^ k2
      * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H7))
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩, ⟨hp2.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩,
      ⟨⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩, hn3⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H5))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize x ^ k2 = X2 at *
  generalize (X2 * b + a) ^ k1 = X3 at *
  generalize I.fn .sinh (c + d * x) = X4 at *
  generalize I.fn .cosh (c + d * x) = X5 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction_holds_real : rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction.HoldsForAllExponents .real := rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction_holds_complex : rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction.HoldsForAllExponents .complex := rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction.conditions rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction.body rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction.result rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Hg1, -, Ho2, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := hz1
  have hp2 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1) (r := P.pow x m * ((x ^ k2)⁻¹
      * x)) 1 (1 - k2) H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : x ^ (-k2) = (x ^ k2)⁻¹ := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1 + -1) (r := P.pow x m
      * (x ^ k2)⁻¹) 1 (-k2) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜)) (r := P.pow x m * (x ^ k2)⁻¹) 1 (-k2) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H7 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2
      * b + a) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1
      * (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r := (x ^ k2
      * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H7))
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩, ⟨hp2.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩,
      ⟨⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩, hn3⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H5))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize x ^ k2 = X2 at *
  generalize (X2 * b + a) ^ k1 = X3 at *
  generalize I.fn .cosh (c + d * x) = X4 at *
  generalize I.fn .sinh (c + d * x) = X5 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction_holds_real : rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction.HoldsForAllExponents .real := rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction_holds_complex : rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction.HoldsForAllExponents .complex := rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy_holds_complex : rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy, rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy_holds_real : rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy, rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy_holds_real_integer_exponents : rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy, rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy_holds_complex : rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy, rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy_holds_real : rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy, rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy_holds_real_integer_exponents : rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy, rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate_holds_real_integer_exponents
