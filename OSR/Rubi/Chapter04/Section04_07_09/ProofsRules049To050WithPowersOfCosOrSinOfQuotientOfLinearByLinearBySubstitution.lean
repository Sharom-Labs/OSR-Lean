module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules032To079WithSinOrCosOfFunctionOrReciprocal
import Mathlib.Data.String.Basic
import OSR.IntegrationFindings
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.SummandsAndFactors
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

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution_holds_real_integer_exponents : rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution, rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate]) (by simp)
    rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution_holds_real_integer_exponents : rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution, rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate]) (by simp)
    rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_real_integer_exponents
