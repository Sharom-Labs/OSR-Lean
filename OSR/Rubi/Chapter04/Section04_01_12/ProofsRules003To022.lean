module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules003To022OfPowersOfSinOrCosOfBinomialInLinear
public import OSR.SymbolicDerivative.Laws
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.Substitution
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:11"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "n") (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .ne (.app2 .mul (.var "n") (.var "f")) (.int 0)]
  priority := 19039
  description := "RUBI 4.1.12 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:11" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#11"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.body (rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.integrals[0]!).2 (rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g0 := hc _ (show rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.conditions[0]! ∈ rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.conditions by simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate])
  rnorm [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g0
  have g1 := hc _ (show rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.conditions[1]! ∈ rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.conditions by simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate])
  rnorm [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g1
  have g2 := hc _ (show rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.conditions[2]! ∈ rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.conditions by simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate])
  rnorm [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g2
  have g3 := hc _ (show rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.conditions[3]! ∈ rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.conditions by simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate])
  rnorm [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g3
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iz : intValue? (0:ℝ) = some 0 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have in2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ht := hF.self_of_nhds
  rnorm [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real] at ht
  obtain ⟨⟨k,hk,dk⟩,_⟩ := ht
  obtain ⟨p,hp⟩ := g0
  obtain ⟨_,j,hj⟩ := g2
  have hN := (intValue?_eq_some_iff _ _).mp hk
  have hP := (intValue?_eq_some_iff _ _).mp hp
  have hJ := (intValue?_eq_some_iff _ _).mp hj
  have kp : 0 < p := by rw [hP] at g1; exact_mod_cast g1
  have hmul : k*j=1 := by
    exact_mod_cast (show (k:ℝ)*(j:ℝ)=1 by rw [←hN,←hJ]; field_simp)
  have unit : k=1 ∨ k= -1 := Int.eq_one_or_neg_one_of_mul_eq_one hmul
  rcases unit with rfl | rfl
  · have h : env "n"=1 := by simpa using hN
    rnorm [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, leftFactorOrSelf, Defined, eval, FieldInterpretation.real, im, hp, h, i1, iz, in2, kp.not_gt]
    refine ⟨g3.2, _, (hasDerivAt_id' t).const_mul (env "f"), ?_⟩
    field_simp [g3.2]
  · have h : env "n"= -1 := by simpa using hN
    have d := (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")).inv (dk (by decide))
    have near := continuousAt_id.eventually_ne (inv_ne_zero (dk (by decide)))
    rnorm [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, leftFactorOrSelf, Defined, eval, FieldInterpretation.real, im, hp, h, i1, iz, in2, kp.not_gt]
    have nz := dk (by decide)
    have hnear := (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne nz
    refine ⟨g3.2, hnear, near, _, d, ?_⟩
    generalize (env "a"+env "b"*Real.sin (env "c"+env "d"*(env "e"+env "f"*t)⁻¹))^p = P
    generalize (env "a"+env "b"*Real.cos (env "c"+env "d"*(env "e"+env "f"*t)⁻¹))^p = Q
    generalize env "e"+env "f"*t = W at nz ⊢
    field_simp [g3.2,nz]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:12"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "n") (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .ne (.app2 .mul (.var "n") (.var "f")) (.int 0)]
  priority := 19679
  description := "RUBI 4.1.12 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:12" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#12"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.body (rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.integrals[0]!).2 (rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g0 := hc _ (show rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.conditions[0]! ∈ rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.conditions by simp [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate])
  rnorm [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g0
  have g1 := hc _ (show rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.conditions[1]! ∈ rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.conditions by simp [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate])
  rnorm [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g1
  have g2 := hc _ (show rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.conditions[2]! ∈ rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.conditions by simp [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate])
  rnorm [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g2
  have g3 := hc _ (show rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.conditions[3]! ∈ rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.conditions by simp [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate])
  rnorm [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g3
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iz : intValue? (0:ℝ) = some 0 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have in2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ht := hF.self_of_nhds
  rnorm [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real] at ht
  obtain ⟨⟨k,hk,dk⟩,_⟩ := ht
  obtain ⟨p,hp⟩ := g0
  obtain ⟨_,j,hj⟩ := g2
  have hN := (intValue?_eq_some_iff _ _).mp hk
  have hP := (intValue?_eq_some_iff _ _).mp hp
  have hJ := (intValue?_eq_some_iff _ _).mp hj
  have kp : 0 < p := by rw [hP] at g1; exact_mod_cast g1
  have hmul : k*j=1 := by
    exact_mod_cast (show (k:ℝ)*(j:ℝ)=1 by rw [←hN,←hJ]; field_simp)
  have unit : k=1 ∨ k= -1 := Int.eq_one_or_neg_one_of_mul_eq_one hmul
  rcases unit with rfl | rfl
  · have h : env "n"=1 := by simpa using hN
    rnorm [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, leftFactorOrSelf, Defined, eval, FieldInterpretation.real, im, hp, h, i1, iz, in2, kp.not_gt]
    refine ⟨g3.2, _, (hasDerivAt_id' t).const_mul (env "f"), ?_⟩
    field_simp [g3.2]
  · have h : env "n"= -1 := by simpa using hN
    have d := (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")).inv (dk (by decide))
    have near := continuousAt_id.eventually_ne (inv_ne_zero (dk (by decide)))
    rnorm [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, leftFactorOrSelf, Defined, eval, FieldInterpretation.real, im, hp, h, i1, iz, in2, kp.not_gt]
    have nz := dk (by decide)
    have hnear := (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne nz
    refine ⟨g3.2, hnear, near, _, d, ?_⟩
    generalize (env "a"+env "b"*Real.sin (env "c"+env "d"*(env "e"+env "f"*t)⁻¹))^p = P
    generalize (env "a"+env "b"*Real.cos (env "c"+env "d"*(env "e"+env "f"*t)⁻¹))^p = Q
    generalize env "e"+env "f"*t = W at nz ⊢
    field_simp [g3.2,nz]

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

/-- integration.rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .eq (.var "n") (.int (-2)),
    .ne (.var "f") (.int 0)]
  priority := 19103
  description := "RUBI 4.1.12 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:10" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#10"

/-- integration.rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:9"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .eq (.var "n") (.int (-2)),
    .ne (.var "f") (.int 0)]
  priority := 19357
  description := "RUBI 4.1.12 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:9" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#9"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The addition formula proves `rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion` in any interpretation having it. -/
theorem rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜)
    (hadd : ∀ a b : 𝕜, I.sin (a + b) = I.sin a * I.cos b + I.cos a * I.sin b) :
    ReductionHolds I "x" rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion.conditions rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion.body rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion.result
      rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion.integrals := by
  intro env _ t _
  refine ⟨fun i hi => Eventually.of_forall fun _ => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> simp [Defined, eval, Toolkit.toInt_two]
  · exact Eventually.of_forall fun _ => by simp [rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion, Defined]
  · simp only [rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion.integrals.map (·.1)) Φ "x" w)
        rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion.result) = fun w => I.sin (env "c") * Φ "I1" w + I.cos (env "c") * Φ "I2" w := by
      funext w
      simp [rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion, eval, Toolkit.toInt_two, hadd]

theorem rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion_holds_real_integer_exponents : rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion.Holds .real := rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion_holds_of_laws_integer_exponents FieldInterpretation.real Real.sin_add

theorem rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion_holds_complex_integer_exponents : rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion.Holds .complex :=
  rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.sin_add

/-- The addition formula proves `rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion`. -/
theorem rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜)
    (hadd : ∀ a b : 𝕜, I.cos (a + b) = I.cos a * I.cos b - I.sin a * I.sin b) :
    ReductionHolds I "x" rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion.conditions rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion.body rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion.result
      rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion.integrals := by
  intro env _ t _
  refine ⟨fun i hi => Eventually.of_forall fun _ => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> simp [Defined, eval, Toolkit.toInt_two]
  · exact Eventually.of_forall fun _ => by simp [rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion, Defined]
  · simp only [rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion.integrals.map (·.1)) Φ "x" w)
        rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion.result) =
        fun w => I.cos (env "c") * Φ "I1" w + -1 * I.sin (env "c") * Φ "I2" w := by
      funext w
      simp [rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp only [rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion, eval, FieldInterpretation.toInt?_cast, Function.update_self, Function.update_apply]
    simp [hadd]
    ring

theorem rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion_holds_real_integer_exponents : rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion.Holds .real := rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion_holds_of_laws_integer_exponents FieldInterpretation.real Real.cos_add

theorem rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion_holds_complex_integer_exponents : rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion.Holds .complex :=
  rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.cos_add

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
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- RUBI rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate: `u = g(x)`. -/
theorem rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (C : DerivativeLaws I) :
    SubstitutionHolds I "x" rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.conditions rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.body rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.result rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.integrals
      rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hm2 : I.toInt? (-2 : 𝕜) = some (-2) := by simpa using FieldInterpretation.toInt?_cast I (-2)
  have h2 : I.toInt? (2 : 𝕜) = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have hm11 : I.toInt? (-1 + -1 : 𝕜) = some (-2) := by
    rw [show (-1 + -1 : 𝕜) = -2 by norm_num]; exact hm2
  refine SymbolicDerivative.substitutionHolds_of_chain_rule C _ (rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.integrals.head!.2) (rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.substs.head!.2) (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (-1))))
    (by decide) (by decide) ?_
  intro env hcs t hF
  have hc4 := hcs (.eq (.var "n") (.int (-2))) (by simp [rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc4
  have hc5 := hcs (.ne (.var "f") (.int 0)) (by simp [rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc5
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, Defined, eval, hkp] at h0
  have hkpp1 : I.toInt? (env "p" + 1) = some (kp + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : I.toInt? (env "p" + 2) = some (kp + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : I.toInt? (env "p" + -1) = some (kp + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : I.toInt? (env "p" + -2) = some (kp + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, Defined, eval, hm2, hc4, hkp] at h0
  casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc5]
  · simp [rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1]
    try tauto
  · simp [rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, eval, derivativeExpr, hm1, hm11, hc5]
    try tauto
  · filter_upwards [hF] with v hv
    simp [rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, Defined, eval, hm1, hm2, h2, hc4, hkp] at hv ⊢
    try tauto
  · simp [rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, eval, derivativeExpr, hm1, hm2, h2, hm11, hc4, hkp]
    try field_simp

theorem rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.Holds .real := rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real DerivativeLaws.real

theorem rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.Holds .complex := rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex DerivativeLaws.complex

/-- RUBI rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate: `u = g(x)`. -/
theorem rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (C : DerivativeLaws I) :
    SubstitutionHolds I "x" rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.conditions rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.body rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.result rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.integrals
      rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hm2 : I.toInt? (-2 : 𝕜) = some (-2) := by simpa using FieldInterpretation.toInt?_cast I (-2)
  have h2 : I.toInt? (2 : 𝕜) = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have hm11 : I.toInt? (-1 + -1 : 𝕜) = some (-2) := by
    rw [show (-1 + -1 : 𝕜) = -2 by norm_num]; exact hm2
  refine SymbolicDerivative.substitutionHolds_of_chain_rule C _ (rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.integrals.head!.2) (rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.substs.head!.2) (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (-1))))
    (by decide) (by decide) ?_
  intro env hcs t hF
  have hc4 := hcs (.eq (.var "n") (.int (-2))) (by simp [rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc4
  have hc5 := hcs (.ne (.var "f") (.int 0)) (by simp [rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc5
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, Defined, eval, hkp] at h0
  have hkpp1 : I.toInt? (env "p" + 1) = some (kp + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : I.toInt? (env "p" + 2) = some (kp + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : I.toInt? (env "p" + -1) = some (kp + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : I.toInt? (env "p" + -2) = some (kp + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, Defined, eval, hm2, hc4, hkp] at h0
  casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc5]
  · simp [rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1]
    try tauto
  · simp [rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, eval, derivativeExpr, hm1, hm11, hc5]
    try tauto
  · filter_upwards [hF] with v hv
    simp [rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, Defined, eval, hm1, hm2, h2, hc4, hkp] at hv ⊢
    try tauto
  · simp [rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, eval, derivativeExpr, hm1, hm2, h2, hm11, hc4, hkp]
    try field_simp

theorem rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.Holds .real := rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real DerivativeLaws.real

theorem rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.Holds .complex := rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex DerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.12 #17: rewriting as the same integral. -/
theorem rubi04_01_12Rule019PowerOfLinearInSinOfBinomialInLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule019PowerOfLinearInSinOfBinomialInLinearUnevaluated.conditions
      rubi04_01_12Rule019PowerOfLinearInSinOfBinomialInLinearUnevaluated.body rubi04_01_12Rule019PowerOfLinearInSinOfBinomialInLinearUnevaluated.result
      rubi04_01_12Rule019PowerOfLinearInSinOfBinomialInLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_12Rule019PowerOfLinearInSinOfBinomialInLinearUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_12Rule019PowerOfLinearInSinOfBinomialInLinearUnevaluated_holds_real : rubi04_01_12Rule019PowerOfLinearInSinOfBinomialInLinearUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_12Rule019PowerOfLinearInSinOfBinomialInLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_12Rule019PowerOfLinearInSinOfBinomialInLinearUnevaluated_holds_complex : rubi04_01_12Rule019PowerOfLinearInSinOfBinomialInLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_12Rule019PowerOfLinearInSinOfBinomialInLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.12 #18: rewriting as the same integral. -/
theorem rubi04_01_12Rule020PowerOfLinearInCosOfBinomialInLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule020PowerOfLinearInCosOfBinomialInLinearUnevaluated.conditions
      rubi04_01_12Rule020PowerOfLinearInCosOfBinomialInLinearUnevaluated.body rubi04_01_12Rule020PowerOfLinearInCosOfBinomialInLinearUnevaluated.result
      rubi04_01_12Rule020PowerOfLinearInCosOfBinomialInLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_12Rule020PowerOfLinearInCosOfBinomialInLinearUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_12Rule020PowerOfLinearInCosOfBinomialInLinearUnevaluated_holds_real : rubi04_01_12Rule020PowerOfLinearInCosOfBinomialInLinearUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_12Rule020PowerOfLinearInCosOfBinomialInLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_12Rule020PowerOfLinearInCosOfBinomialInLinearUnevaluated_holds_complex : rubi04_01_12Rule020PowerOfLinearInCosOfBinomialInLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_12Rule020PowerOfLinearInCosOfBinomialInLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.12 #11: rewriting as another integral. -/
theorem rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.conditions
      rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.body rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.result
      rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.integrals rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, ⟨hn1, hri1⟩, hn2, hn3⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hrt := PowerAlgebraLaws.defined_and_pow_pow_inv_sub_one K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow (e + f * t) n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow (e + f * t) n), P.powDefined (a + b * I.sin (c + d * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c + d * x) (fc.sin _) (((hasDerivAt_id'
      (P.pow (e + f * t) n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb2.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow (e + f * v) n) h1
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hb1 hb2 h1
  generalize P.pow (a + b * I.sin (c + d * P.pow (e + f * t) n)) p = W1 at *
  have hsc1 := fc.sq (c + d * P.pow (e + f * t) n)
  generalize I.sin (c + d * P.pow (e + f * t) n) = sn1 at *
  generalize I.cos (c + d * P.pow (e + f * t) n) = cs1 at *
  generalize P.pow (e + f * t) n = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : a + b * sn1 = z2 at *
  field_simp

theorem rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_real : rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_off_all_cuts : rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

theorem rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_complex : rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_off_all_cuts

/-- 4.1.12 #12: rewriting as another integral. -/
theorem rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.conditions
      rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.body rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.result
      rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.integrals rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, ⟨hn1, hri1⟩, hn2, hn3⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hrt := PowerAlgebraLaws.defined_and_pow_pow_inv_sub_one K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow (e + f * t) n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow (e + f * t) n), P.powDefined (a + b * I.cos (c + d * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c + d * x) (fc.cos _) (((hasDerivAt_id'
      (P.pow (e + f * t) n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb2.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow (e + f * v) n) h1
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hb1 hb2 h1
  generalize P.pow (a + b * I.cos (c + d * P.pow (e + f * t) n)) p = W1 at *
  have hsc1 := fc.sq (c + d * P.pow (e + f * t) n)
  generalize I.sin (c + d * P.pow (e + f * t) n) = sn1 at *
  generalize I.cos (c + d * P.pow (e + f * t) n) = cs1 at *
  generalize P.pow (e + f * t) n = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : a + b * cs1 = z2 at *
  field_simp

theorem rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_real : rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_off_all_cuts : rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

theorem rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_complex : rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_off_all_cuts

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_01_12Rule021PowerOfLinearInSinOfBinomialInLinearUnevaluated_holds_real : rubi04_01_12Rule021PowerOfLinearInSinOfBinomialInLinearUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_12Rule021PowerOfLinearInSinOfBinomialInLinearUnevaluated_holds_complex : rubi04_01_12Rule021PowerOfLinearInSinOfBinomialInLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_12Rule022PowerOfLinearInCosOfBinomialInLinearUnevaluated_holds_real : rubi04_01_12Rule022PowerOfLinearInCosOfBinomialInLinearUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_12Rule022PowerOfLinearInCosOfBinomialInLinearUnevaluated_holds_complex : rubi04_01_12Rule022PowerOfLinearInCosOfBinomialInLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitution_holds_complex_integer_exponents : rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitution, rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitution_holds_real_integer_exponents : rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitution, rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution_holds_complex : rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "n") (.var "f")) (.int 0))]
    (by simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution, rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (by simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution_holds_real : rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "n") (.var "f")) (.int 0))]
    (by simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution, rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (by simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution_holds_real_integer_exponents : rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "n") (.var "f")) (.int 0))]
    (by simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution, rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (by simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution_holds_complex : rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "n") (.var "f")) (.int 0))]
    (by simp [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution, rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (by simp [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution_holds_real : rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "n") (.var "f")) (.int 0))]
    (by simp [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution, rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (by simp [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution_holds_real_integer_exponents : rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "n") (.var "f")) (.int 0))]
    (by simp [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution, rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (by simp [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitution_holds_complex_integer_exponents : rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitution, rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitution_holds_real_integer_exponents : rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitution, rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_real_integer_exponents
