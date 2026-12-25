module

public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules001To100
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.IntegrationFindings
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:49"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .sin (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "x")) (.pow (.var "d") (.int (-1)))))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19042
  description := "RUBI 4.7.9 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:49" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#49"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate.body (rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate.integrals[0]!).2 (rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g0 := hc _ (show rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[0]! ∈ rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, im, i2] at g0
  have g1 := hc _ (show rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[1]! ∈ rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, im, i2] at g1
  have g2 := hc _ (show rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[2]! ∈ rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, im, i2] at g2
  have g3 := hc _ (show rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[3]! ∈ rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, im, i2] at g3
  obtain ⟨j, hn⟩ := g0
  have hj := (intValue?_eq_some_iff _ _).1 hn
  have jpos : 0 < j := by rw [hj] at g1; exact_mod_cast g1
  have ht := hF.self_of_nhds
  rnorm [rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate, leftFactorOrSelf, Defined, eval, FieldInterpretation.real, im, i2, hn] at hF ht ⊢
  have den : env "c"+env "d"*t ≠ 0 := by tauto
  have D := (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")).inv den
  have hnear : ∀ᶠ u in 𝓝 ((env "c"+env "d"*t)⁻¹), u ≠ 0 :=
    continuousAt_id.eventually_ne (inv_ne_zero den)
  have heq : env "b"*env "e"*(env "d")⁻¹ + -(env "e"*(env "b"*env "c"+ -(env "a"*env "d"))*(env "c"+env "d"*t)⁻¹*(env "d")⁻¹) =
      env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹ := by field_simp; ring
  refine ⟨g3, hF.1, ⟨⟨g3, fun hj => by omega⟩, hnear⟩, _, D, ?_⟩
  rw [heq]
  generalize Real.sin (env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹)^j = Y
  field_simp [den,g3]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:50"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .cos (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "x")) (.pow (.var "d") (.int (-1)))))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19683
  description := "RUBI 4.7.9 #50"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:50" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#50"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate.body (rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate.integrals[0]!).2 (rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g0 := hc _ (show rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[0]! ∈ rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, im, i2] at g0
  have g1 := hc _ (show rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[1]! ∈ rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, im, i2] at g1
  have g2 := hc _ (show rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[2]! ∈ rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, im, i2] at g2
  have g3 := hc _ (show rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[3]! ∈ rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, im, i2] at g3
  obtain ⟨j, hn⟩ := g0
  have hj := (intValue?_eq_some_iff _ _).1 hn
  have jpos : 0 < j := by rw [hj] at g1; exact_mod_cast g1
  have ht := hF.self_of_nhds
  rnorm [rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate, leftFactorOrSelf, Defined, eval, FieldInterpretation.real, im, i2, hn] at hF ht ⊢
  have den : env "c"+env "d"*t ≠ 0 := by tauto
  have D := (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")).inv den
  have hnear : ∀ᶠ u in 𝓝 ((env "c"+env "d"*t)⁻¹), u ≠ 0 :=
    continuousAt_id.eventually_ne (inv_ne_zero den)
  have heq : env "b"*env "e"*(env "d")⁻¹ + -(env "e"*(env "b"*env "c"+ -(env "a"*env "d"))*(env "c"+env "d"*t)⁻¹*(env "d")⁻¹) =
      env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹ := by field_simp; ring
  refine ⟨g3, hF.1, ⟨⟨g3, fun hj => by omega⟩, hnear⟩, _, D, ?_⟩
  rw [heq]
  generalize Real.cos (env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹)^j = Y
  field_simp [den,g3]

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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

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

/-- integration.rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9528
  description := "RUBI 4.7.9 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:32" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#32"

/-- integration.rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:47"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.app2 .mul (.var "a") (.var "x"))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "c", "d", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19361
  description := "RUBI 4.7.9 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:47" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#47"

/-- integration.rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:48"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .mul (.var "a") (.var "x"))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "c", "d", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19105
  description := "RUBI 4.7.9 #48"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:48" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#48"

/-- rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy with NeQ[b, 0] (numerically checked) -/
def rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9015
  description := "rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy with NeQ[b, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:26" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#26"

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

theorem rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.conditions
    rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.body rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.result rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.integrals
    rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.substs
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  have hk : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkn] at h'
    exact_mod_cast h'
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.body →
      env "c" + env "d" * w ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one] at h
    tauto
  have hL0 := hD t hF.self_of_nhds
  have hu0 : (env "c" + env "d" * t)⁻¹ ≠ 0 := inv_ne_zero hL0
  have hsub : substitutedValueAt FieldInterpretation.real env rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.substs "x" "I1" t =
      (env "c" + env "d" * t)⁻¹ := by
    simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
  have hpos : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t)⁻¹, u ≠ 0 := eventually_ne_nhds hu0
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hD w hw]
    · rw [hsub]
      filter_upwards [hpos] with u hu
      simp [Defined, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hu, hk0]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hd]
    · simp only [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          (Real.sin (env "a" * (env "c" + env "d" * t)⁻¹) ^ k * ((env "c" + env "d" * t) ^ 2))
          (env "c" + env "d" * t)⁻¹ := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
      have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
      have h := (hΦ'.comp t (hL.inv hL0)).const_mul (-(env "d")⁻¹)
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.integrals.map (·.1))
            rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.substs Φ "x" w) rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.result) =
          fun w => -(env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w)⁻¹ := by
        funext w
        simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      refine h.congr_deriv ?_
      have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.body =
          Real.sin (env "a" * (env "c" + env "d" * t)⁻¹) ^ k := by
        simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one]
      rw [hEF]
      generalize Real.sin (env "a" * (env "c" + env "d" * t)⁻¹) ^ k = R
      field_simp

theorem rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.Holds .complex := by
  show SubstitutionHolds FieldInterpretation.complex "x" rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.conditions
    rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.body rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.result rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.integrals
    rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.substs
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, hkn] at h
  have hk : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkn] at h'
    have h'' : (0 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.body →
      env "c" + env "d" * w ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, hkn, Toolkit.intValue_complex_neg_one] at h
    tauto
  have hL0 := hD t hF.self_of_nhds
  have hu0 : (env "c" + env "d" * t)⁻¹ ≠ 0 := inv_ne_zero hL0
  have hsub : substitutedValueAt FieldInterpretation.complex env rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.substs "x" "I1" t =
      (env "c" + env "d" * t)⁻¹ := by
    simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
  have hpos : ∀ᶠ u : ℂ in 𝓝 (env "c" + env "d" * t)⁻¹, u ≠ 0 := eventually_ne_nhds hu0
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hD w hw]
    · rw [hsub]
      filter_upwards [hpos] with u hu
      simp [Defined, eval, FieldInterpretation.complex, hkn, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hu, hk0]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_complex_neg_one, hd]
    · simp only [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          (Complex.sin (env "a" * (env "c" + env "d" * t)⁻¹) ^ k * ((env "c" + env "d" * t) ^ 2))
          (env "c" + env "d" * t)⁻¹ := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.complex, hkn, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
      have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
      have h := (hΦ'.comp t (hL.inv hL0)).const_mul (-(env "d")⁻¹)
      have hfun : (fun w => eval FieldInterpretation.complex
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.complex env (rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.integrals.map (·.1))
            rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.substs Φ "x" w) rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.result) =
          fun w => -(env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w)⁻¹ := by
        funext w
        simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
      rw [hfun]
      refine h.congr_deriv ?_
      have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate.body =
          Complex.sin (env "a" * (env "c" + env "d" * t)⁻¹) ^ k := by
        simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate, eval, FieldInterpretation.complex, hkn, Toolkit.intValue_complex_neg_one]
      rw [hEF]
      generalize Complex.sin (env "a" * (env "c" + env "d" * t)⁻¹) ^ k = R
      field_simp

theorem rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.conditions
    rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.body rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.result rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.integrals
    rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.substs
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  have hk : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkn] at h'
    exact_mod_cast h'
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.body →
      env "c" + env "d" * w ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one] at h
    tauto
  have hL0 := hD t hF.self_of_nhds
  have hu0 : (env "c" + env "d" * t)⁻¹ ≠ 0 := inv_ne_zero hL0
  have hsub : substitutedValueAt FieldInterpretation.real env rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.substs "x" "I1" t =
      (env "c" + env "d" * t)⁻¹ := by
    simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
  have hpos : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t)⁻¹, u ≠ 0 := eventually_ne_nhds hu0
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hD w hw]
    · rw [hsub]
      filter_upwards [hpos] with u hu
      simp [Defined, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hu, hk0]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hd]
    · simp only [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          (Real.cos (env "a" * (env "c" + env "d" * t)⁻¹) ^ k * ((env "c" + env "d" * t) ^ 2))
          (env "c" + env "d" * t)⁻¹ := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
      have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
      have h := (hΦ'.comp t (hL.inv hL0)).const_mul (-(env "d")⁻¹)
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.integrals.map (·.1))
            rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.substs Φ "x" w) rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.result) =
          fun w => -(env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w)⁻¹ := by
        funext w
        simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      refine h.congr_deriv ?_
      have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.body =
          Real.cos (env "a" * (env "c" + env "d" * t)⁻¹) ^ k := by
        simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one]
      rw [hEF]
      generalize Real.cos (env "a" * (env "c" + env "d" * t)⁻¹) ^ k = R
      field_simp

theorem rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.Holds .complex := by
  show SubstitutionHolds FieldInterpretation.complex "x" rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.conditions
    rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.body rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.result rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.integrals
    rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.substs
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, hkn] at h
  have hk : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkn] at h'
    have h'' : (0 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.body →
      env "c" + env "d" * w ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, hkn, Toolkit.intValue_complex_neg_one] at h
    tauto
  have hL0 := hD t hF.self_of_nhds
  have hu0 : (env "c" + env "d" * t)⁻¹ ≠ 0 := inv_ne_zero hL0
  have hsub : substitutedValueAt FieldInterpretation.complex env rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.substs "x" "I1" t =
      (env "c" + env "d" * t)⁻¹ := by
    simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
  have hpos : ∀ᶠ u : ℂ in 𝓝 (env "c" + env "d" * t)⁻¹, u ≠ 0 := eventually_ne_nhds hu0
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hD w hw]
    · rw [hsub]
      filter_upwards [hpos] with u hu
      simp [Defined, eval, FieldInterpretation.complex, hkn, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hu, hk0]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_complex_neg_one, hd]
    · simp only [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          (Complex.cos (env "a" * (env "c" + env "d" * t)⁻¹) ^ k * ((env "c" + env "d" * t) ^ 2))
          (env "c" + env "d" * t)⁻¹ := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.complex, hkn, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
      have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
      have h := (hΦ'.comp t (hL.inv hL0)).const_mul (-(env "d")⁻¹)
      have hfun : (fun w => eval FieldInterpretation.complex
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.complex env (rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.integrals.map (·.1))
            rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.substs Φ "x" w) rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.result) =
          fun w => -(env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w)⁻¹ := by
        funext w
        simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
      rw [hfun]
      refine h.congr_deriv ?_
      have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.body =
          Complex.cos (env "a" * (env "c" + env "d" * t)⁻¹) ^ k := by
        simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, eval, FieldInterpretation.complex, hkn, Toolkit.intValue_complex_neg_one]
      rw [hEF]
      generalize Complex.cos (env "a" * (env "c" + env "d" * t)⁻¹) ^ k = R
      field_simp

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.conditions rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.body
    rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.result rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.body →
      Real.cos (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.cos (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one, RealFunctions.sec]
        at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨hcw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, en1, hm0, hq0, Toolkit.intValue_real_neg_one, RealFunctions.sec, hcw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sin (env "c" + env "d" * t)) ^ q * ((Real.cos (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, hkk, RealFunctions.sec]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sin (env "c" + env "d" * t)) ^ q * ((Real.cos (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.cos (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, en1, Toolkit.intValue_real_neg_one, RealFunctions.sec]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.sin (env "c" + env "d" * t)) ^ q *
        ((Real.cos (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.cos (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, RealFunctions.sec]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hct, hDt⟩ := hD t hF.self_of_nhds
    have eB : ((Real.cos (env "c" + env "d" * t))⁻¹) ^ (k) =
        ((Real.cos (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.cos (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.cos (env "c" + env "d" * t))⁻¹) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.sin (env "c" + env "d" * t)) ^ (q) = QA
    generalize ((Real.cos (env "c" + env "d" * t))⁻¹) ^ (k - 1) = QB
    generalize hE : env "a" + env "b" * Real.cos (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_real_integer_exponents : rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy.conditions rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy.body
    rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy.result rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧ (m < 0 → env "e" + env "f" * w ≠ 0) ∧
      (q < 0 → Real.cos (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, RealFunctions.csc]
        at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, en1, Toolkit.intValue_real_neg_one, RealFunctions.csc, hsw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cos (env "c" + env "d" * t)) ^ q * ((Real.sin (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, hkk, RealFunctions.csc]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.cos (env "c" + env "d" * t)) ^ q * ((Real.sin (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, en1, Toolkit.intValue_real_neg_one, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy.body =
        (env "e" + env "f" * t) ^ m * (Real.cos (env "c" + env "d" * t)) ^ q *
        ((Real.sin (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, RealFunctions.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hst, hDt, -⟩ := hD t hF.self_of_nhds
    have eB : ((Real.sin (env "c" + env "d" * t))⁻¹) ^ (k) =
        ((Real.sin (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.sin (env "c" + env "d" * t))⁻¹) := by
      rw [← zpow_add_one₀ (inv_ne_zero hst), sub_add_cancel]
    rw [eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.cos (env "c" + env "d" * t)) ^ (q) = QA
    generalize ((Real.sin (env "c" + env "d" * t))⁻¹) ^ (k - 1) = QB
    generalize hE : env "a" + env "b" * Real.sin (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.9 #26** with `b ≠ 0`, `m > 0` and `n > 0`: `cos / (a + b cos) = 1/b - (a/b) / (a + b cos)`. -/
theorem rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.conditions rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.body rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.result rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg_n := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  rcases hk_p : I.toInt? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_p : env "p" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hj : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_n
    rw [h_n] at hg_n
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_n
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.body → (env "a" + env "b" * I.cos (env "c" + env "d" * w)) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at h
    tauto
  have hD' : ∀ w, Defined I (Function.update env "x" w) rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.body →
      Defined I (Function.update env "x" w) rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.body := fun _ h => h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hA := hD w hw
      have hw' := hw
      simp [rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at hw'
      simp [Defined, eval, hk_m, hk_n, hk_p, e1, e1', Toolkit.toInt_neg_one, hA]
      exact ⟨hw'.1.1, fun h => absurd h (by omega)⟩
    · filter_upwards [hF] with w hw
      have hA := hD w hw
      have hw' := hw
      simp [rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at hw'
      simp [Defined, eval, hk_m, hk_n, hk_p, e1, e1', Toolkit.toInt_neg_one, hA]
      exact ⟨hw'.1.1, fun h => absurd h (by omega)⟩
  · exact Eventually.of_forall fun w => by
      simp [rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hb0]
  · simp only [rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ k * I.sin (env "c" + env "d" * t) ^ l * I.cos (env "c" + env "d" * t) ^ (j - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, hk_p, e1, e1']
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ k * I.sin (env "c" + env "d" * t) ^ l * I.cos (env "c" + env "d" * t) ^ (j - 1) * (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, hk_p, e1, e1', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.body = (env "e" + env "f" * t) ^ k * I.sin (env "c" + env "d" * t) ^ l * I.cos (env "c" + env "d" * t) ^ j * (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.result) =
        fun w => 1 * (env "b")⁻¹ * Φ "I1" w + -1 * env "a" * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hS : I.cos (env "c" + env "d" * t) ^ j = I.cos (env "c" + env "d" * t) ^ (j - 1) * I.cos (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hS]
    have hAA : (env "a" + env "b" * I.cos (env "c" + env "d" * t)) * (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ ht
    have hbb : env "b" * (env "b")⁻¹ = 1 := mul_inv_cancel₀ hb0
    generalize (env "e" + env "f" * t) ^ k = P
    generalize I.cos (env "c" + env "d" * t) ^ (j - 1) = R
    generalize I.sin (env "c" + env "d" * t) ^ l = Q
    generalize (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ = Ai at hAA ⊢
    generalize (env "b")⁻¹ = bi at hbb ⊢
    linear_combination (-((P * Q * R) * bi)) * hAA + ((P * Q * R) * I.cos (env "c" + env "d" * t) * Ai) * hbb

theorem rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.Holds .real :=
  rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate.Holds .complex :=
  rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy.conditions rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy.body
        rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy.result rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p,
      env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, Hg3, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨⟨H5, H6⟩, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f * x) ^ k1) k1
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.sin (c + d * x)) (e := (k3 : 𝕜)) (r := I.sin (c + d * x) ^ k3) k3
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := I.cos (c + d * x)) (e := (k2 : 𝕜)) (r := I.cos (c + d * x) ^ k2) k2
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hz1 : I.cos (c + d * x) ^ (k2 - 1) = I.cos (c + d * x) ^ k2 * (I.cos (c + d * x))⁻¹ :=
      zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := I.cos (c + d * x)) (e := (k2 : 𝕜) + -1 * 1) (r := I.cos
      (c + d * x) ^ k2 * (I.cos (c + d * x))⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp4.1⟩, ⟨⟨hp1.1, hp2.1⟩, hp4.1⟩, H8⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : I.cos (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.sin (c + d * x) = X1 at *
  generalize I.cos (c + d * x) = X2 at *
  generalize (e + f * x) ^ k1 = X3 at *
  generalize X1 ^ k3 = X4 at *
  generalize X2 ^ k2 = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy_holds_real : rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy.HoldsForAllExponents .real :=
    rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy_holds_complex : rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy.HoldsForAllExponents .complex :=
    rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

/-- integration.rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 10613
  description := "RUBI 4.7.9 #28"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:28" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#28"

theorem rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.conditions rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.body
    rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.result rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have hqne : q ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "p") (.int 0)) (by simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, (intValue?_eq_some_iff _ _).1 hkq, hz] at h
  have hkne : k ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, (intValue?_eq_some_iff _ _).1 hkk, hz] at h
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.cos (env "c" + env "d" * w) ≠ 0 ∧
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧ (q < 0 → Real.sin (env "c" + env "d" * w) ≠ 0) ∧
      (k < 0 → Real.cot (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, ep1, en1, Toolkit.intValue_real_neg_one, hsw] at hDw ⊢
      try grind
  · filter_upwards with w
    simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sin (env "c" + env "d" * t)) ^ (q - 1) *
        (Real.cot (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, ep1, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sin (env "c" + env "d" * t)) ^ (q - 1) *
        (Real.cot (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.cos (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, ep1, en1, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.sin (env "c" + env "d" * t)) ^ q *
        (Real.cot (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.cos (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hst, hDt, -, hqt, hkt⟩ := hD t hF.self_of_nhds
    have eA : (Real.sin (env "c" + env "d" * t)) ^ (q) =
        (Real.sin (env "c" + env "d" * t)) ^ (q - 1) * (Real.sin (env "c" + env "d" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Real.sin (env "c" + env "d" * t)) (q - 1) 1
        (by by_cases h : q < 0; exacts [Or.inl (hqt h), Or.inr (by omega)])
      rwa [show q - 1 + ((1 : ℕ) : ℤ) = q by push_cast; ring, pow_one] at this
    have eB : (Real.cot (env "c" + env "d" * t)) ^ (k) =
        (Real.cot (env "c" + env "d" * t)) ^ (k - 1) * (Real.cot (env "c" + env "d" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Real.cot (env "c" + env "d" * t)) (k - 1) 1
        (by by_cases h : k < 0; exacts [Or.inl (hkt h), Or.inr (by omega)])
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eA, eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.sin (env "c" + env "d" * t)) ^ (q - 1) = QA
    generalize (Real.cot (env "c" + env "d" * t)) ^ (k - 1) = QB
    simp only [Real.cot_eq_cos_div_sin]
    generalize hE : env "a" + env "b" * Real.cos (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.conditions rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.body
    rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.result rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq, hkk] at h
  have hqne : q ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "p") (.int 0)) (by simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, (intValue?_eq_some_iff _ _).1 hkq, hz] at h
  have hkne : k ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, (intValue?_eq_some_iff _ _).1 hkk, hz] at h
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.body →
      Complex.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Complex.cos (env "c" + env "d" * w) ≠ 0 ∧
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧ (q < 0 → Complex.sin (env "c" + env "d" * w) ≠ 0) ∧
      (k < 0 → Complex.cot (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq, hkk,
        Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, ep1, en1, Toolkit.intValue_complex_neg_one, hsw] at hDw ⊢
      try grind
  · filter_upwards with w
    simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.sin (env "c" + env "d" * t)) ^ (q - 1) *
        (Complex.cot (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkm, ep1, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.sin (env "c" + env "d" * t)) ^ (q - 1) *
        (Complex.cot (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Complex.cos (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkm, ep1, en1, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.sin (env "c" + env "d" * t)) ^ q *
        (Complex.cot (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.cos (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, hkq, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hst, hDt, -, hqt, hkt⟩ := hD t hF.self_of_nhds
    have eA : (Complex.sin (env "c" + env "d" * t)) ^ (q) =
        (Complex.sin (env "c" + env "d" * t)) ^ (q - 1) * (Complex.sin (env "c" + env "d" * t)) :=
        by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Complex.sin (env "c" + env "d" * t)) (q - 1) 1
        (by by_cases h : q < 0; exacts [Or.inl (hqt h), Or.inr (by omega)])
      rwa [show q - 1 + ((1 : ℕ) : ℤ) = q by push_cast; ring, pow_one] at this
    have eB : (Complex.cot (env "c" + env "d" * t)) ^ (k) =
        (Complex.cot (env "c" + env "d" * t)) ^ (k - 1) * (Complex.cot (env "c" + env "d" * t)) :=
        by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Complex.cot (env "c" + env "d" * t)) (k - 1) 1
        (by by_cases h : k < 0; exacts [Or.inl (hkt h), Or.inr (by omega)])
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eA, eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.sin (env "c" + env "d" * t)) ^ (q - 1) = QA
    generalize (Complex.cot (env "c" + env "d" * t)) ^ (k - 1) = QB
    simp only [Complex.cot_eq_cos_div_sin]
    generalize hE : env "a" + env "b" * Complex.cos (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

/-- integration.rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 10614
  description := "RUBI 4.7.9 #29"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:29" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#29"

theorem rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate.conditions rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate.body
    rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate.result rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have hkne : k ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, (intValue?_eq_some_iff _ _).1 hkk, hz] at h
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧ (q < 0 → Real.cos (env "c" + env "d" * w) ≠ 0) ∧
      (k < 0 → Real.cot (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, en1, ep1', Toolkit.intValue_real_neg_one,
          hsw] at hDw ⊢
      try grind
  · filter_upwards with w
    simp [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cos (env "c" + env "d" * t)) ^ q * (Real.cot (env "c" + env "d" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, hkk]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.cos (env "c" + env "d" * t)) ^ (q + 1) *
        (Real.cot (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, ep1', Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.cos (env "c" + env "d" * t)) ^ q *
        (Real.cot (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hst, hDt, -, hqt, hkt⟩ := hD t hF.self_of_nhds
    have eA : (Real.cos (env "c" + env "d" * t)) ^ (q + 1) =
        (Real.cos (env "c" + env "d" * t)) ^ (q) * (Real.cos (env "c" + env "d" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Real.cos (env "c" + env "d" * t)) (q) 1
        (by by_cases h : q < 0; exacts [Or.inl (hqt h), Or.inr (by omega)])
      rwa [show q + ((1 : ℕ) : ℤ) = q + 1 by push_cast; ring, pow_one] at this
    have eB : (Real.cot (env "c" + env "d" * t)) ^ (k) =
        (Real.cot (env "c" + env "d" * t)) ^ (k - 1) * (Real.cot (env "c" + env "d" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Real.cot (env "c" + env "d" * t)) (k - 1) 1
        (by by_cases h : k < 0; exacts [Or.inl (hkt h), Or.inr (by omega)])
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eA, eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.cos (env "c" + env "d" * t)) ^ (q) = QA
    generalize (Real.cot (env "c" + env "d" * t)) ^ (k - 1) = QB
    simp only [Real.cot_eq_cos_div_sin]
    generalize hE : env "a" + env "b" * Real.sin (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate.conditions rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate.body
    rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate.result rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq, hkk] at h
  have hkne : k ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, (intValue?_eq_some_iff _ _).1 hkk, hz] at h
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate.body →
      Complex.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Complex.sin (env "c" + env "d" * w) ≠ 0 ∧
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧ (q < 0 → Complex.cos (env "c" + env "d" * w) ≠ 0) ∧
      (k < 0 → Complex.cot (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq, hkk,
        Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, hkq, hkk, en1, ep1',
          Toolkit.intValue_complex_neg_one, hsw] at hDw ⊢
      try grind
  · filter_upwards with w
    simp [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.cos (env "c" + env "d" * t)) ^ q * (Complex.cot (env "c" + env "d" * t)) ^ k) t :=
        by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkm, hkq, hkk]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.cos (env "c" + env "d" * t)) ^ (q + 1) *
        (Complex.cot (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Complex.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkm, en1, ep1', Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.cos (env "c" + env "d" * t)) ^ q *
        (Complex.cot (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.sin (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, hkq, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hst, hDt, -, hqt, hkt⟩ := hD t hF.self_of_nhds
    have eA : (Complex.cos (env "c" + env "d" * t)) ^ (q + 1) =
        (Complex.cos (env "c" + env "d" * t)) ^ (q) * (Complex.cos (env "c" + env "d" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Complex.cos (env "c" + env "d" * t)) (q) 1
        (by by_cases h : q < 0; exacts [Or.inl (hqt h), Or.inr (by omega)])
      rwa [show q + ((1 : ℕ) : ℤ) = q + 1 by push_cast; ring, pow_one] at this
    have eB : (Complex.cot (env "c" + env "d" * t)) ^ (k) =
        (Complex.cot (env "c" + env "d" * t)) ^ (k - 1) * (Complex.cot (env "c" + env "d" * t)) :=
        by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Complex.cot (env "c" + env "d" * t)) (k - 1) 1
        (by by_cases h : k < 0; exacts [Or.inl (hkt h), Or.inr (by omega)])
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eA, eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.cos (env "c" + env "d" * t)) ^ (q) = QA
    generalize (Complex.cot (env "c" + env "d" * t)) ^ (k - 1) = QB
    simp only [Complex.cot_eq_cos_div_sin]
    generalize hE : env "a" + env "b" * Complex.sin (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

/-- rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy with NeQ[b, 0] (numerically checked) -/
def rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 9120
  description := "rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy with NeQ[b, 0] (numerically checked)"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:27" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#27"

/-- **4.7.9 #27** with `b ≠ 0`, `n ≠ 0`, `p ≠ 0`: `cos tan = sin` splits `cos tan / (a + b sin)`.** -/
theorem rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜)
    (htan : ∀ u : 𝕜, I.tanDefined u → I.tan u * I.cos u = I.sin u) :
    ReductionHolds I "x" rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.conditions rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.body rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.result rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hp_n : j ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, h_n, hz] at h
  rcases hk_p : I.toInt? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_p : env "p" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hp_p : l ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "p") (.int 0)) (by simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, h_p, hz] at h
  have e1 : I.toInt? (env "n" + -1 * 1) = some (j + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -1) = some (j + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e2 : I.toInt? (env "p" + -1 * 1) = some (l + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2' : I.toInt? (env "p" + -1) = some (l + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at h0
  have htd : I.tanDefined (env "c" + env "d" * t) := by tauto
  have hA0 : (env "a" + env "b" * I.sin (env "c" + env "d" * t)) ≠ 0 := by tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at hw
      simp [Defined, eval, hk_m, hk_n, hk_p, e1, e1', e2, e2', Toolkit.toInt_neg_one]
      first | done | grind
  · exact Eventually.of_forall fun w => by simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hb0]
  · simp only [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((((env "e" + (env "f" * t)) ^ k * I.cos (env "c" + (env "d" * t)) ^ (l + ((-1) * 1))) * I.tan (env "c" + (env "d" * t)) ^ (j + ((-1) * 1)))) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, hk_p, e1, e1', e2, e2', Toolkit.toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (((((env "e" + (env "f" * t)) ^ k * I.cos (env "c" + (env "d" * t)) ^ (l + ((-1) * 1))) * I.tan (env "c" + (env "d" * t)) ^ (j + ((-1) * 1))) * (env "a" + (env "b" * I.sin (env "c" + (env "d" * t))))⁻¹)) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, hk_p, e1, e1', e2, e2', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.body = ((((env "e" + (env "f" * t)) ^ k * I.cos (env "c" + (env "d" * t)) ^ l) * I.tan (env "c" + (env "d" * t)) ^ j) * (env "a" + (env "b" * I.sin (env "c" + (env "d" * t))))⁻¹) := by
      simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.result) =
        fun w => (((1 * (env "b")⁻¹) * Φ "I1" w) + ((((-1) * env "a") * (env "b")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hs_j : I.tan (env "c" + env "d" * t) ^ j = I.tan (env "c" + env "d" * t) ^ (j - 1) * I.tan (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (by by_cases h : j < 0; exacts [Or.inl (by tauto), Or.inr (by omega)]), sub_add_cancel]
    have hs_l : I.cos (env "c" + env "d" * t) ^ l = I.cos (env "c" + env "d" * t) ^ (l - 1) * I.cos (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (by by_cases h : l < 0; exacts [Or.inl (by tauto), Or.inr (by omega)]), sub_add_cancel]
    rw [hs_j, hs_l, show j + -1 * 1 = j - 1 by ring, show l + -1 * 1 = l - 1 by ring]

    have hts := htan _ htd
    have hAA : (env "a" + env "b" * I.sin (env "c" + env "d" * t)) * (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ hA0
    have haa : env "b" * (env "b")⁻¹ = 1 := mul_inv_cancel₀ hb0
    generalize (env "e" + env "f" * t) ^ k = P
    generalize I.tan (env "c" + env "d" * t) ^ (j - 1) = Tn1
    generalize I.cos (env "c" + env "d" * t) ^ (l - 1) = Cp1
    generalize (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹ = Ai at hAA ⊢
    generalize (env "b")⁻¹ = ai at haa ⊢
    linear_combination (P * Tn1 * Cp1) * ((-ai) * hAA + (I.sin (env "c" + env "d" * t) * Ai) * haa - Ai * hts)

theorem rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .real :=
  rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real (fun u hu => by
    show Real.tan u * Real.cos u = Real.sin u
    rw [Real.tan_eq_sin_div_cos]; exact div_mul_cancel₀ _ hu)

theorem rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .complex :=
  rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex (fun u hu => by
    show Complex.tan u * Complex.cos u = Complex.sin u
    rw [Complex.tan]; exact div_mul_cancel₀ _ hu)

/-- rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopy with NeQ[a, 0] (numerically checked) -/
def rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9087
  description := "rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopy with NeQ[a, 0] (numerically checked)"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:30" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#30"

/-- **4.7.9 #30** with `a ≠ 0`, `n ≠ 0`: with `sin = tan cos`, `tan / (a + b cos) = tan/a - (b/a) sin / (a + b cos)`.** -/
theorem rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜)
    (htan : ∀ u : 𝕜, I.tanDefined u → I.tan u * I.cos u = I.sin u) :
    ReductionHolds I "x" rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate.conditions rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate.body rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate.result rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have ha0 : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hp_n : j ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, h_n, hz] at h
  rcases hk_p : I.toInt? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_p : env "p" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have e1 : I.toInt? (env "n" + -1 * 1) = some (j + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -1) = some (j + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e2 : I.toInt? (env "p" + 1) = some (l + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at h0
  have htd : I.tanDefined (env "c" + env "d" * t) := by tauto
  have hA0 : (env "a" + env "b" * I.cos (env "c" + env "d" * t)) ≠ 0 := by tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at hw
      simp [Defined, eval, hk_m, hk_n, hk_p, e1, e1', e2, Toolkit.toInt_neg_one]
      first | done | grind
  · exact Eventually.of_forall fun w => by simp [rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, ha0]
  · simp only [rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((((env "e" + (env "f" * t)) ^ k * I.sin (env "c" + (env "d" * t)) ^ l) * I.tan (env "c" + (env "d" * t)) ^ j)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, hk_p, e1, e1', e2, Toolkit.toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (((((env "e" + (env "f" * t)) ^ k * I.sin (env "c" + (env "d" * t)) ^ (l + 1)) * I.tan (env "c" + (env "d" * t)) ^ (j + ((-1) * 1))) * (env "a" + (env "b" * I.cos (env "c" + (env "d" * t))))⁻¹)) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, hk_p, e1, e1', e2, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate.body = ((((env "e" + (env "f" * t)) ^ k * I.sin (env "c" + (env "d" * t)) ^ l) * I.tan (env "c" + (env "d" * t)) ^ j) * (env "a" + (env "b" * I.cos (env "c" + (env "d" * t))))⁻¹) := by
      simp [rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate.result) =
        fun w => (((1 * (env "a")⁻¹) * Φ "I1" w) + ((((-1) * env "b") * (env "a")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hs_j : I.tan (env "c" + env "d" * t) ^ j = I.tan (env "c" + env "d" * t) ^ (j - 1) * I.tan (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (by by_cases h : j < 0; exacts [Or.inl (by tauto), Or.inr (by omega)]), sub_add_cancel]
    have hs_l : I.sin (env "c" + env "d" * t) ^ (l + 1) = I.sin (env "c" + env "d" * t) ^ l * I.sin (env "c" + env "d" * t) := Toolkit.zpow_add_one_of _ _ (by by_cases h : l < 0; exacts [Or.inl (by tauto), Or.inr (by omega)])
    rw [hs_j, hs_l, show j + -1 * 1 = j - 1 by ring]

    have hts := htan _ htd
    have hAA : (env "a" + env "b" * I.cos (env "c" + env "d" * t)) * (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ hA0
    have haa : env "a" * (env "a")⁻¹ = 1 := mul_inv_cancel₀ ha0
    generalize (env "e" + env "f" * t) ^ k = P
    generalize I.tan (env "c" + env "d" * t) ^ (j - 1) = Tn1
    generalize I.sin (env "c" + env "d" * t) ^ l = Sp
    generalize (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ = Ai at hAA ⊢
    generalize (env "a")⁻¹ = ai at haa ⊢
    linear_combination (P * Tn1 * Sp) * ((I.tan (env "c" + env "d" * t) * Ai) * haa - (I.tan (env "c" + env "d" * t) * ai) * hAA + (env "b" * ai * Ai) * hts)

theorem rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate.Holds .real :=
  rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real (fun u hu => by
    show Real.tan u * Real.cos u = Real.sin u
    rw [Real.tan_eq_sin_div_cos]; exact div_mul_cancel₀ _ hu)

theorem rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate.Holds .complex :=
  rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex (fun u hu => by
    show Complex.tan u * Complex.cos u = Complex.sin u
    rw [Complex.tan]; exact div_mul_cancel₀ _ hu)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy.conditions rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy.body rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy.result rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a, env "b" = b at *
  have H4 := hc
  obtain ⟨⟨⟨H5, H6⟩, H7, H8⟩, H9⟩ := hF
  have hp4 := L.shift (v := I.cos (c + d * x)) (e := p + -1 * 1) (r := P.pow (I.cos (c + d * x)) p * (I.cos (c + d * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := I.tan (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.tan (c + d * x)) n * (I.tan (c + d * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨H5, hp4.1⟩, H7, hp5.1⟩, ⟨⟨H5, hp4.1⟩, H7, hp5.1⟩, H9⟩, ⟨H4, H4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (I.cos (c + d * x)) p * P.pow (e + f * x) m * P.pow (I.tan (c + d * x)) n)) / (I.tan (c + d * x) * (a + b * I.sin (c + d * x)))) (L.fn.tan_eq (c + d * x)) ?_
  have hx1 : I.cos (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx2 : I.tan (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.cos (c + d * x) = X1 at *
  generalize I.tan (c + d * x) = X2 at *
  generalize P.pow (e + f * x) m = X3 at *
  generalize P.pow X1 p = X4 at *
  generalize P.pow X2 n = X5 at *
  generalize I.sin (c + d * x) = X6 at *
  generalize eD1 : a + b * X6 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_real : rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .real := rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_complex : rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex := rubi04_07_09Rule027LinearPowerTimesCosPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopy.conditions rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopy.body rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopy.result rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a, env "b" = b at *
  have H4 := hc
  obtain ⟨⟨⟨H5, H6⟩, H7, H8⟩, H9⟩ := hF
  have hp4 := L.shift (v := I.sin (c + d * x)) (e := p + -1 * 1) (r := P.pow (I.sin (c + d * x)) p * (I.sin (c + d * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := I.fn .cot (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.fn .cot (c + d * x)) n * (I.fn .cot (c + d * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨H5, hp4.1⟩, H7, hp5.1⟩, ⟨⟨H5, hp4.1⟩, H7, hp5.1⟩, H9⟩, ⟨H4, H4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (I.fn .cot (c + d * x)) n * P.pow (e + f * x) m * P.pow (I.sin (c + d * x)) p)) / (I.fn .cot (c + d * x) * (a + b * I.cos (c + d * x)))) (L.fn.cot_eq (c + d * x)) ?_
  have hx1 : I.fn .cot (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx2 : I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize I.sin (c + d * x) = X1 at *
  generalize I.fn .cot (c + d * x) = X2 at *
  generalize P.pow (e + f * x) m = X3 at *
  generalize P.pow X1 p = X4 at *
  generalize P.pow X2 n = X5 at *
  generalize I.cos (c + d * x) = X6 at *
  generalize eD1 : a + b * X6 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopy_holds_real : rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopy.HoldsForAllExponents .real := rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopy_holds_complex : rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopy.HoldsForAllExponents .complex := rubi04_07_09Rule028LinearPowerTimesSinPowerTimesCotPowerOverLinearInCosExpansionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopy.conditions rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopy.body rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopy.result rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a, env "b" = b at *
  have H3 := hc
  obtain ⟨⟨⟨H5, H6⟩, H7, H8⟩, H9⟩ := hF
  have hp4 := L.shift (v := I.cos (c + d * x)) (e := p + 1) (r := P.pow (I.cos (c + d * x)) p * I.cos (c + d * x)) 1 (1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := I.fn .cot (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.fn .cot (c + d * x)) n * (I.fn .cot (c + d * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨H5, H6⟩, H7, H8⟩, ⟨⟨H5, hp4.1⟩, H7, hp5.1⟩, H9⟩, ⟨H3, H3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (I.cos (c + d * x)) p * P.pow (I.fn .cot (c + d * x)) n * P.pow (e + f * x) m * b * I.sin (c + d * x)) / (a * I.fn .cot (c + d * x) * (a + b * I.sin (c + d * x)))) (L.fn.cot_eq (c + d * x)) ?_
  have hx1 : I.fn .cot (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx2 : I.sin (c + d * x) ≠ 0 := (L.fn.cot_ne _ H7)
  generalize I.cos (c + d * x) = X1 at *
  generalize I.fn .cot (c + d * x) = X2 at *
  generalize P.pow (e + f * x) m = X3 at *
  generalize P.pow X1 p = X4 at *
  generalize P.pow X2 n = X5 at *
  generalize I.sin (c + d * x) = X6 at *
  generalize eD1 : a + b * X6 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopy_holds_real : rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .real := rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopy_holds_complex : rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex := rubi04_07_09Rule029LinearPowerTimesCosPowerTimesCotPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopy.conditions rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopy.body rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopy.result rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a, env "b" = b at *
  have H3 := hc
  obtain ⟨⟨⟨H5, H6⟩, H7, H8⟩, H9⟩ := hF
  have hp4 := L.shift (v := I.sin (c + d * x)) (e := p + 1) (r := P.pow (I.sin (c + d * x)) p * I.sin (c + d * x)) 1 (1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := I.tan (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.tan (c + d * x)) n * (I.tan (c + d * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨H5, H6⟩, H7, H8⟩, ⟨⟨H5, hp4.1⟩, H7, hp5.1⟩, H9⟩, ⟨H3, H3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (e + f * x) m * P.pow (I.sin (c + d * x)) p * P.pow (I.tan (c + d * x)) n * b * I.cos (c + d * x)) / (a * I.tan (c + d * x) * (a + b * I.cos (c + d * x)))) (L.fn.tan_eq (c + d * x)) ?_
  have hx1 : I.cos (c + d * x) ≠ 0 := (L.fn.tan_ne _ H7)
  have hx2 : I.tan (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.sin (c + d * x) = X1 at *
  generalize I.tan (c + d * x) = X2 at *
  generalize P.pow (e + f * x) m = X3 at *
  generalize P.pow X1 p = X4 at *
  generalize P.pow X2 n = X5 at *
  generalize I.cos (c + d * x) = X6 at *
  generalize eD1 : a + b * X6 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopy_holds_real : rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopy.HoldsForAllExponents .real := rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopy_holds_complex : rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopy.HoldsForAllExponents .complex := rubi04_07_09Rule030LinearPowerTimesSinPowerTimesTanPowerOverLinearInCosExpansionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy.conditions rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy.body rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy.result rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a, env "b" = b at *
  have H3 := hc
  obtain ⟨⟨⟨H5, H6⟩, H7, H8⟩, H9⟩ := hF
  have hp4 := L.shift (v := I.fn .csc (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.fn .csc (c + d * x)) n * (I.fn .csc (c + d * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, and_true]
  refine ⟨⟨⟨⟨H5, H6⟩, H7, H8⟩, ⟨⟨H5, H6⟩, H7, hp4.1⟩, H9⟩, ⟨H3, H3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (I.cos (c + d * x)) p * P.pow (I.fn .csc (c + d * x)) n * P.pow (e + f * x) m * b) / (a * (a + b * I.sin (c + d * x)))) (L.fn.sin_csc (c + d * x)) ?_
  have hx1 : I.fn .csc (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.cos (c + d * x) = X1 at *
  generalize I.fn .csc (c + d * x) = X2 at *
  generalize P.pow (e + f * x) m = X3 at *
  generalize P.pow X1 p = X4 at *
  generalize P.pow X2 n = X5 at *
  generalize I.sin (c + d * x) = X6 at *
  generalize eD1 : a + b * X6 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_real : rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .real := rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_complex : rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex := rubi04_07_09Rule031LinearPowerTimesCosPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy_holds_complex_integer_exponents : rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy, rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate]) (by simp)
    rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy_holds_real_integer_exponents : rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopy, rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate]) (by simp)
    rubi04_07_09Rule026LinearPowerTimesSinPowerTimesCosPowerOverLinearInCosExpansionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansion_holds_real_integer_exponents : rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansion, rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate]) (by simp)
    rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitution_holds_complex_integer_exponents : rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitution, rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate]) (by simp)
    rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitution_holds_real_integer_exponents : rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitution, rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate]) (by simp)
    rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitution_holds_complex_integer_exponents : rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitution, rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate]) (by simp)
    rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitution_holds_real_integer_exponents : rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitution, rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate]) (by simp)
    rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution_holds_real_integer_exponents : rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution, rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate]) (by simp)
    rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution_holds_real_integer_exponents : rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution, rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate]) (by simp)
    rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_real_integer_exponents
