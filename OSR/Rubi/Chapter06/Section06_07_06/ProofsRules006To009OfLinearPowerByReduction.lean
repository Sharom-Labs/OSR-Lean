module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_06.StatedRules001To024
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.Hyperbolic
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.MiscellaneousHyperbolic
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Syntax
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.6: proofs (core v2 layout, docs/core-v2.md) -/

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
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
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

def Section06_07_06.hyperbolicPowerBaseDerivative {f : ℝ → ℝ} {u t : ℝ} (_ : HasDerivAt f u t) : ℝ := u

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "m", "p"]
  conditions := [.eq (.var "p") (.int 1),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.var "n")) (.int 0)]
  priority := 9822
  description := "RUBI 6.7.6 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:6" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#6"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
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

set_option maxHeartbeats 1000000 in
theorem rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate_holds_real_integer_exponents : rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.Holds .real := by
  refine reduction_holds_real_of_direct_hasDerivAt _ (leftSummandOrSelfOfSum rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.result) (rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm] at hz
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hn] at hz
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have im1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : FieldInterpretation.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : FieldInterpretation.real.toInt? (env "n"+(1)) = some (n+(1)) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have ep := hc (.eq (.var "p") (.int 1)) (by simp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval] at ep
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g2 := hc (.ne (.app2 .mul (.var "b") (.var "n")) (.int 0)) (by simp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g2
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : ((env "b" * env "n")) ≠ 0 := by trigSimp [mul_eq_zero] at g2 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined FieldInterpretation.real (Function.update env "x" v) rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.body) :
      (n < 0 → (FieldInterpretation.real.fn .sech (env "a"+env "b"*v)) ≠ 0) := by
    trigSimp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep] at hv
    tauto
  have tanhDef (z : ℝ) : FieldInterpretation.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : FieldInterpretation.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : FieldInterpretation.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : FieldInterpretation.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : FieldInterpretation.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : FieldInterpretation.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    have hneg : n < 0 → (FieldInterpretation.real.fn .sech (env "a"+env "b"*v)) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    have valid : (FieldInterpretation.real.fn .sech (env "a"+env "b"*t)) ≠ 0 ∨ 0 ≤ n := by
      by_cases hk : n<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := hasDerivAt_real_zpow_comp (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t) m (Or.inr (le_of_lt hmPos))
    have df := (hasDerivAt_real_sech _).comp t (Toolkit.hasDerivAt_real_linear (env "a") (env "b") t)
    have dv := hasDerivAt_real_zpow_comp df n valid
    have dp := ((du.const_mul (-1:ℝ)).mul dv).mul_const ((env "b" * env "n"))⁻¹
    refine ⟨Section06_07_06.hyperbolicPowerBaseDerivative dp, ?_, ?_⟩
    · trigSimp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, Section06_07_06.hyperbolicPowerBaseDerivative] at dp ⊢
      exact dp
    · trigSimp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, Section06_07_06.hyperbolicPowerBaseDerivative]
      have nz : (FieldInterpretation.real.fn .sech (env "a"+env "b"*t)) ≠ 0 := by
        change (1 / Real.cosh (env "a"+env "b"*t)) ≠ 0
        exact div_ne_zero one_ne_zero (Real.cosh_pos _).ne'
      have step : (FieldInterpretation.real.fn .sech (env "a"+env "b"*t))^n = (FieldInterpretation.real.fn .sech (env "a"+env "b"*t))^(n-1)*(FieldInterpretation.real.fn .sech (env "a"+env "b"*t)) := by
        simpa only [show n-1+1=n by omega] using zpow_succ_eq_zpow_mul_self (FieldInterpretation.real.fn .sech (env "a"+env "b"*t)) (n-1) (Or.inl nz)
      simp only [← em, ← en, step]
      field_simp [denominator]
      ring_nf

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "m", "p"]
  conditions := [.eq (.var "p") (.int 1),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.var "n")) (.int 0)]
  priority := 9823
  description := "RUBI 6.7.6 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:7" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#7"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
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

set_option maxHeartbeats 1000000 in
theorem rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate_holds_real_integer_exponents : rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate.Holds .real := by
  refine reduction_holds_real_of_direct_hasDerivAt _ (leftSummandOrSelfOfSum rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate.result) (rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm] at hz
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hn] at hz
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have im1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : FieldInterpretation.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : FieldInterpretation.real.toInt? (env "n"+(1)) = some (n+(1)) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have ep := hc (.eq (.var "p") (.int 1)) (by simp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval] at ep
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g2 := hc (.ne (.app2 .mul (.var "b") (.var "n")) (.int 0)) (by simp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g2
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : ((env "b" * env "n")) ≠ 0 := by trigSimp [mul_eq_zero] at g2 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined FieldInterpretation.real (Function.update env "x" v) rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate.body) :
      (n < 0 → (FieldInterpretation.real.fn .csch (env "a"+env "b"*v)) ≠ 0) ∧ Real.sinh (env "a"+env "b"*v) ≠ 0 := by
    change (n < 0 → (FieldInterpretation.real.fn .csch (env "a"+env "b"*v)) ≠ 0) ∧ FieldInterpretation.real.fnDefined .csch (env "a"+env "b"*v)
    trigSimp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep] at hv
    tauto
  have tanhDef (z : ℝ) : FieldInterpretation.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : FieldInterpretation.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : FieldInterpretation.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : FieldInterpretation.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : FieldInterpretation.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : FieldInterpretation.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    rcases h with ⟨h, pole⟩
    have argNonzero : env "a"+env "b"*v ≠ 0 := by intro hh; rw [hh,Real.sinh_zero] at pole; exact pole rfl
    have hneg : n < 0 → (FieldInterpretation.real.fn .csch (env "a"+env "b"*v)) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    rcases ht with ⟨ht, pole⟩
    have valid : (FieldInterpretation.real.fn .csch (env "a"+env "b"*t)) ≠ 0 ∨ 0 ≤ n := by
      by_cases hk : n<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := hasDerivAt_real_zpow_comp (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t) m (Or.inr (le_of_lt hmPos))
    have df := (hasDerivAt_real_csch pole).comp t (Toolkit.hasDerivAt_real_linear (env "a") (env "b") t)
    have dv := hasDerivAt_real_zpow_comp df n valid
    have dp := ((du.const_mul (-1:ℝ)).mul dv).mul_const ((env "b" * env "n"))⁻¹
    refine ⟨Section06_07_06.hyperbolicPowerBaseDerivative dp, ?_, ?_⟩
    · trigSimp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, Section06_07_06.hyperbolicPowerBaseDerivative] at dp ⊢
      exact dp
    · trigSimp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, Section06_07_06.hyperbolicPowerBaseDerivative]
      have nz : (FieldInterpretation.real.fn .csch (env "a"+env "b"*t)) ≠ 0 := by
        change (1 / Real.sinh (env "a"+env "b"*t)) ≠ 0
        exact div_ne_zero one_ne_zero pole
      have step : (FieldInterpretation.real.fn .csch (env "a"+env "b"*t))^n = (FieldInterpretation.real.fn .csch (env "a"+env "b"*t))^(n-1)*(FieldInterpretation.real.fn .csch (env "a"+env "b"*t)) := by
        simpa only [show n-1+1=n by omega] using zpow_succ_eq_zpow_mul_self (FieldInterpretation.real.fn .csch (env "a"+env "b"*t)) (n-1) (Or.inl nz)
      simp only [← em, ← en, step]
      field_simp [denominator]
      ring_nf

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9824
  description := "RUBI 6.7.6 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:8" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#8"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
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

set_option maxHeartbeats 1000000 in
theorem rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate.Holds .real := by
  refine reduction_holds_real_of_direct_hasDerivAt _ (leftSummandOrSelfOfSum rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate.result) (rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm] at hz
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hn] at hz
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have im1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : FieldInterpretation.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : FieldInterpretation.real.toInt? (env "n"+(1)) = some (n+(1)) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g3 := hc (.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g3
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : ((env "b" * (env "n" + (1)))) ≠ 0 := by trigSimp [mul_eq_zero] at g3 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined FieldInterpretation.real (Function.update env "x" v) rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate.body) :
      (n < 0 → (FieldInterpretation.real.fn .tanh (env "a"+env "b"*v)) ≠ 0) := by
    trigSimp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at hv
    tauto
  have tanhDef (z : ℝ) : FieldInterpretation.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : FieldInterpretation.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : FieldInterpretation.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : FieldInterpretation.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : FieldInterpretation.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : FieldInterpretation.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    have hneg : (n+1) < 0 → (FieldInterpretation.real.fn .tanh (env "a"+env "b"*v)) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    have valid : (FieldInterpretation.real.fn .tanh (env "a"+env "b"*t)) ≠ 0 ∨ 0 ≤ (n+1) := by
      by_cases hk : (n+1)<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := hasDerivAt_real_zpow_comp (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t) m (Or.inr (le_of_lt hmPos))
    have df := (hasDerivAt_real_tanh _).comp t (Toolkit.hasDerivAt_real_linear (env "a") (env "b") t)
    have dv := hasDerivAt_real_zpow_comp df (n+1) valid
    have dp := (du.mul dv).mul_const ((env "b" * (env "n" + (1))))⁻¹
    refine ⟨Section06_07_06.hyperbolicPowerBaseDerivative dp, ?_, ?_⟩
    · trigSimp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, Section06_07_06.hyperbolicPowerBaseDerivative] at dp ⊢
      exact dp
    · trigSimp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, Section06_07_06.hyperbolicPowerBaseDerivative]
      simp only [← em, ← en]
      field_simp [denominator]
      ring_nf

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9825
  description := "RUBI 6.7.6 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:9" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#9"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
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

set_option maxHeartbeats 1000000 in
theorem rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate_holds_real_integer_exponents : rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate.Holds .real := by
  refine reduction_holds_real_of_direct_hasDerivAt _ (leftSummandOrSelfOfSum rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate.result) (rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm] at hz
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hn] at hz
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have im1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : FieldInterpretation.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : FieldInterpretation.real.toInt? (env "n"+(1)) = some (n+(1)) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g3 := hc (.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g3
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : ((env "b" * (env "n" + (1)))) ≠ 0 := by trigSimp [mul_eq_zero] at g3 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined FieldInterpretation.real (Function.update env "x" v) rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate.body) :
      (n < 0 → (FieldInterpretation.real.fn .coth (env "a"+env "b"*v)) ≠ 0) ∧ Real.sinh (env "a"+env "b"*v) ≠ 0 := by
    change (n < 0 → (FieldInterpretation.real.fn .coth (env "a"+env "b"*v)) ≠ 0) ∧ FieldInterpretation.real.fnDefined .csch (env "a"+env "b"*v)
    trigSimp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at hv
    tauto
  have tanhDef (z : ℝ) : FieldInterpretation.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : FieldInterpretation.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : FieldInterpretation.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : FieldInterpretation.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : FieldInterpretation.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : FieldInterpretation.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    rcases h with ⟨h, pole⟩
    have argNonzero : env "a"+env "b"*v ≠ 0 := by intro hh; rw [hh,Real.sinh_zero] at pole; exact pole rfl
    have hneg : (n+1) < 0 → (FieldInterpretation.real.fn .coth (env "a"+env "b"*v)) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    rcases ht with ⟨ht, pole⟩
    have valid : (FieldInterpretation.real.fn .coth (env "a"+env "b"*t)) ≠ 0 ∨ 0 ≤ (n+1) := by
      by_cases hk : (n+1)<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := hasDerivAt_real_zpow_comp (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t) m (Or.inr (le_of_lt hmPos))
    have df := (hasDerivAt_real_coth pole).comp t (Toolkit.hasDerivAt_real_linear (env "a") (env "b") t)
    have dv := hasDerivAt_real_zpow_comp df (n+1) valid
    have dp := ((du.const_mul (-1:ℝ)).mul dv).mul_const ((env "b" * (env "n" + (1))))⁻¹
    refine ⟨Section06_07_06.hyperbolicPowerBaseDerivative dp, ?_, ?_⟩
    · trigSimp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, Section06_07_06.hyperbolicPowerBaseDerivative] at dp ⊢
      exact dp
    · trigSimp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, Section06_07_06.hyperbolicPowerBaseDerivative]
      simp only [← em, ← en]
      field_simp [denominator]
      ring_nf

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

omit [CharZero 𝕜] in
/-- 6.7.6 #6: lowering `m` by 1. -/
theorem rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.conditions
      rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.body rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.result
      rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  simp only [K.pow_one] at *
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.tanh_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sech (a + b * v)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (Toolkit.hasDerivAt_fieldInterpretation_sech fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 hp1
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow ((I.fn UnaryOperation.cosh (a + b * t))⁻¹) n = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  have hsc2 := fc.hsq (a + b * t)
  generalize I.fn UnaryOperation.sinh (a + b * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W3 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate_holds_real : rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate_holds_off_all_cuts : rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate_holds_complex : rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- 6.7.6 #7: lowering `m` by 1. -/
theorem rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate.conditions
      rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate.body rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate.result
      rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  simp only [K.pow_one] at *
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.coth_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.csch (a + b * v)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (Toolkit.hasDerivAt_fieldInterpretation_csch fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 hp1
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow ((I.fn UnaryOperation.sinh (a + b * t))⁻¹) n = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  have hsc2 := fc.hsq (a + b * t)
  generalize I.fn UnaryOperation.sinh (a + b * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W3 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate_holds_real : rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate_holds_off_all_cuts : rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate_holds_complex : rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- 6.7.6 #8: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate.conditions
      rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate.body rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate.result
      rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := fc.tanh_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.tanh (a + b * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.tanh (a + b * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (Toolkit.hasDerivAt_tanh_of_cosh_ne_zero fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.tanh (a + b * t)) (n + 1) = P.pow (I.fn UnaryOperation.tanh (a + b * t)) n *
    (I.fn UnaryOperation.tanh (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * t) * (I.fn UnaryOperation.cosh (a + b * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * t) * (I.fn UnaryOperation.cosh (a + b * t))⁻¹) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (a + b * t)
  generalize I.fn UnaryOperation.sinh (a + b * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W4 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb40
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate_holds_real : rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate_holds_off_all_cuts : rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate_holds_complex : rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- 6.7.6 #9: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate.conditions
      rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate.body rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate.result
      rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := fc.coth_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.coth (a + b * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.coth (a + b * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (Toolkit.hasDerivAt_coth_of_sinh_ne_zero fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.coth (a + b * t)) (n + 1) = P.pow (I.fn UnaryOperation.coth (a + b * t)) n *
    (I.fn UnaryOperation.coth (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * t) * (I.fn UnaryOperation.sinh (a + b * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * t) * (I.fn UnaryOperation.sinh (a + b * t))⁻¹) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (a + b * t)
  generalize I.fn UnaryOperation.sinh (a + b * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W4 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb40
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate_holds_real : rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate_holds_off_all_cuts : rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate_holds_complex : rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReduction_holds_complex : rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReduction, rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReduction])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReduction_holds_real : rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReduction, rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReduction])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReduction_holds_real_integer_exponents : rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReduction, rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReduction])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReduction_holds_complex : rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReduction, rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReduction])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReduction_holds_real : rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReduction, rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReduction])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReduction_holds_real_integer_exponents : rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReduction, rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReduction])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopy_holds_complex : rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopy, rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopy])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopy_holds_real : rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopy, rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopy])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopy_holds_real_integer_exponents : rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopy, rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopy])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReduction_holds_complex : rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReduction, rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReduction_holds_real : rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReduction, rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReduction_holds_real_integer_exponents : rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReduction, rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate_holds_real_integer_exponents
