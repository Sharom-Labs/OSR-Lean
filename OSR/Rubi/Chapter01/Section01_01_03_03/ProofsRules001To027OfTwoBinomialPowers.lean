module

public import OSR.Rubi.Chapter01.Section01_01_03.Lemmas
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.LinearCombinationNear
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.Sine
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.TrinomialSupport
import OSR.Toolkit.WeakerConditions

import OSR.Toolkit.CubeRootCubic
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.LogAbs
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.complex_sin_three_halves_ne_zero _root_.OSR.Toolkit.complex_sin_three_ne_zero _root_.OSR.Toolkit.complex_sin_two_ne_zero _root_.OSR.Toolkit.complex_sin_half_ne_zero _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.complex_log_three_ne_zero _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_cos_three_halves_ne_zero _root_.OSR.Toolkit.complex_cos_three_ne_zero _root_.OSR.Toolkit.complex_cos_two_ne_zero _root_.OSR.Toolkit.complex_cos_half_ne_zero _root_.OSR.Toolkit.complex_cos_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CalculusRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply And.intro
       all_goals first | (apply _root_.OSR.Rubi.Section04_03_09.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | assumption | (filter_upwards with w; simp)))

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_03_03Rule003TwoBinomialPowersSubstitution_holds_real_integer_exponents : rubi01_01_03_03Rule003TwoBinomialPowersSubstitution.Holds .real := by
  apply Section01.reciprocal_substitution_holds_real
  intro env guards t source
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_03Rule003TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hn] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_03Rule003TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_03Rule003TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hq] at H
  have val := (intValue?_eq_some_iff _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [rubi01_01_03_03Rule003TwoBinomialPowersSubstitution])).2.2
    have H : env "n" < 0 := by simpa [eval,FieldInterpretation.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq_some_iff _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro z hz
    normalise [rubi01_01_03_03Rule003TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq] at hz
    tauto
  · intro w w0 sourceW
    normalise [rubi01_01_03_03Rule003TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,w0] at sourceW
    normalise [rubi01_01_03_03Rule003TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,w0]
    all_goals aesop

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

set_option maxHeartbeats 1500000 in
end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p")) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "a1") (.var "a2")) (.int (-1))))
  independent := ["a1", "b1", "a2", "b2", "c", "d", "n", "p", "non2"]
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "a1") (.var "a2")) (.int 0)]
  priority := 5010
  description := "RUBI 1.1.3.3 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:11" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#11"

def rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.var "a") (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "n", "p", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2))) (.int 1)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "a") (.var "c")) (.int 0)]
  priority := 3130
  description := "RUBI 1.1.3.3 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:8" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#8"

/-- rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy with NeQ[Multiply[b1, b2, Add[Multiply[n, Add[p, 1]], 1]], 0] (numerically checked) -/
def rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p")) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p")) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p"))))]
  independent := ["a1", "b1", "a2", "b2", "c", "d", "n", "p", "non2"]
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0)]
  priority := 9108
  description := "rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy with NeQ[Multiply[b1, b2, Add[Multiply[n, Add[p, 1]], 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:16" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#16"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Section01_01_03_03.provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- rubi01_01_03_03Rule007TwoBinomialPowersReduction with NeQ[Multiply[a, n, Add[p, 1]], 0]; NeQ[Multiply[a, Add[p, 1]], 0] -/
def rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "q")) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["a", "b", "c", "d", "n", "p", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0), .gt (.var "q") (.int 0), .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9271
  description := "rubi01_01_03_03Rule007TwoBinomialPowersReduction with NeQ[Multiply[a, n, Add[p, 1]], 0]; NeQ[Multiply[a, Add[p, 1]], 0]"
  provenance := Section01_01_03_03.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:5" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#5"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.conditions rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.body rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.result rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at heq
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have gq := hc (.gt (.var "q") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate])
  rcases hk_p : I.toInt? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, Defined, eval, hk_p] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, Defined, eval, hk_p, hk_n] at h
  rcases hk_q : I.toInt? (env "q") with _ | kq
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, Defined, eval, hk_p, hk_n, hk_q] at h
  have h_p : env "p" = (kp : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_q : env "q" = (kq : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  have hkq : 0 < kq := by
    simp only [Condition.Holds, Defined, eval, true_and] at gq
    rw [h_q] at gq
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((kq : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using gq
    exact_mod_cast (hlt _ _).1 h'
  have ep1 : I.toInt? (env "p" + 1) = some (kp + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have eq1 : I.toInt? (env "q" + -1 * 1) = some (kq - 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have eq1' : I.toInt? (env "q" + -1) = some (kq - 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have hq0 : ¬ kq < 0 := by omega
  have hq1 : ¬ kq - 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.body → (j < 0 → w ≠ 0) ∧ (kp < 0 → (env "a" + env "b" * w ^ j) ≠ 0) := by
    intro w h
    simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, Defined, eval, hk_p, hk_q, hk_n, ep1, eq1, eq1', Toolkit.toInt_neg_one, hq0] at h
    first | exact ⟨h.1.1, h.1.2⟩ | exact ⟨h.1, h.2.1⟩ | tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [Defined, eval, hk_p, hk_q, hk_n, ep1, eq1, eq1', Toolkit.toInt_neg_one, hq1]
    first | exact ⟨⟨h1, fun h => h2 (by omega)⟩, h1⟩ | exact ⟨h1, fun h => h2 (by omega), h1⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_p, hk_q, hk_n, ep1, eq1, eq1', Toolkit.toInt_neg_one, hq0, hA0]
    first | exact ⟨⟨h1, fun h => h2 (by omega)⟩, h1⟩ | exact ⟨h1, fun h => h2 (by omega), h1⟩ | (trace_state; sorry)
  · simp only [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨ht0, hA0'⟩ := hBody t hF.self_of_nhds
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht0 h)
      · exact Or.inr (by omega)
    have hAk : (env "a" + env "b" * t ^ j) ≠ 0 ∨ 0 ≤ kp := by
      by_cases h : kp < 0
      · exact Or.inl (hA0' h)
      · exact Or.inr (by omega)
    have hAk1 : (env "a" + env "b" * t ^ j) ≠ 0 ∨ 0 ≤ kp + 1 := by
      rcases hAk with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t ^ j) ^ (kp + 1) * (env "c" + env "d" * t ^ j) ^ (kq - 1)) t := by
      convert hΦ using 1
      simp [eval, hk_p, hk_q, hk_n, ep1, eq1, eq1', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.body = (env "a" + env "b" * t ^ j) ^ kp * (env "c" + env "d" * t ^ j) ^ kq := by
      simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, eval, hk_p, hk_q, hk_n, ep1, eq1, eq1', Toolkit.toInt_neg_one]
    set W1 := (env "a" * env "n" * (env "p" + 1))⁻¹ with hW1_def
    have hW2e : (env "a" * (env "p" + 1))⁻¹ = env "n" * W1 := by
      rw [hW1_def]; casesm* _ ∧ _; field_simp
    have hU : env "a" * env "n" * (env "p" + 1) * W1 = 1 := by
      rw [hW1_def]; exact mul_inv_cancel₀ (by simp only [ne_eq, mul_eq_zero, not_or]; tauto)
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.result) =
        fun w => -1 * w * (env "a" + env "b" * w ^ j) ^ (kp + 1) * (env "c" + env "d" * w ^ j) ^ kq * W1 + -1 * env "c" * env "q" * (env "n" * W1) * Φ "I1" w := by
      funext w
      rw [← hW2e]
      simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, eval, assignmentWithIntegralValues, hk_p, hk_q, hk_n, ep1, eq1, eq1', Toolkit.toInt_neg_one, hW1_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hY := hasDerivAt_zpow j t hx
    have hAd : HasDerivAt (fun w => (env "a" + env "b" * w ^ j)) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t := (hY.const_mul _).const_add _
    have hCd : HasDerivAt (fun w => (env "c" + env "d" * w ^ j)) (env "d" * ((j : 𝕜) * t ^ (j - 1))) t := (hY.const_mul _).const_add _
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (kp + 1) _ hAk1) hAd
    have hCp := HasDerivAt.comp t (hasDerivAt_zpow kq _ (Or.inr (by omega))) hCd
    have hX : HasDerivAt (fun w : 𝕜 => -1 * w) (-1 * 1) t := (hasDerivAt_id' t).const_mul _
    refine ((((hX.mul hAp).mul hCp).mul_const W1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have k1 : (j : 𝕜) * t ^ (j - 1) * t = (j : 𝕜) * t ^ j := by
      rcases em (j = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ j - 1 := by
          by_cases h : j < 0
          · exact Or.inl (ht0 h)
          · exact Or.inr (by omega)
        rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    rw [Toolkit.zpow_add_one_of _ _ hAk, show (env "c" + env "d" * t ^ j) ^ kq = (env "c" + env "d" * t ^ j) ^ (kq - 1) * (env "c" + env "d" * t ^ j) by rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]]
    generalize (env "a" + env "b" * t ^ j) ^ kp = Ap
    generalize (env "c" + env "d" * t ^ j) ^ (kq - 1) = Cq1
    generalize t ^ (j - 1) = T1 at k1 ⊢
    generalize t ^ j = Y at k1 ⊢
    clear_value W1
    simp only [h_p, h_n, h_q] at hU heq ⊢
    push_cast
    linear_combination (Ap*Cq1*(Y*env "d" + env "c")) * hU + (-Ap*Cq1*W1*Y*env "b"*env "d"*(kp : 𝕜) - Ap*Cq1*W1*Y*env "b"*env "d"*(kq : 𝕜) - Ap*Cq1*W1*Y*env "b"*env "d" - Ap*Cq1*W1*env "a"*env "d"*(kq : 𝕜) - Ap*Cq1*W1*env "b"*env "c"*(kp : 𝕜) - Ap*Cq1*W1*env "b"*env "c") * k1 + (-Ap*Cq1*W1*Y^2*env "b"*env "d" - Ap*Cq1*W1*Y*env "b"*env "c" - Ap*Cq1*W1*env "a"*(Y*env "d" + env "c")) * heq

theorem rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_real_integer_exponents : rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.Holds .real := rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.Holds .complex := rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- **1.1.3.3 #11** with `a1 * a2 ≠ 0`. -/
theorem rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.conditions rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.body
      rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.result := by
  intro env hc t hF
  have hA : env "a1" * env "a2" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "a1") (.var "a2")) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hcross : env "a2" * env "b1" + env "a1" * env "b2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1"))
      (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hcoef : env "a1" * env "a2" * env "d" +
      -1 * env "b1" * env "b2" * env "c" * (env "n" * (env "p" + 1) + 1) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d"))
      (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2"))
        (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))
          (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hhalf : env "non2" = env "n" * (2 : 𝕜)⁻¹ := by
    have h := hc (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))
      (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate])
    have h' : (2 : 𝕜) ≠ 0 ∧ env "non2" = env "n" * (2 : 𝕜)⁻¹ := by
      simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one] using h
    exact h'.2
  rcases hkr : I.toInt? (env "non2") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkr] at h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkp] at h
  have hr : env "non2" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkr
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hj : j = 2 * k := by
    have hcast : (j : 𝕜) = 2 * (k : 𝕜) := by
      rw [hr, hn] at hhalf
      calc
        (j : 𝕜) = 2 * ((j : 𝕜) * 2⁻¹) := by field_simp
        _ = 2 * (k : 𝕜) := by rw [← hhalf]
    exact_mod_cast hcast
  have hExp : I.toInt? (env "n" * (2 : 𝕜)⁻¹) = some k :=
    (I.toInt?_eq _ _).2 (by rw [hn, hj]; push_cast; field_simp)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.body →
      (k < 0 → w ≠ 0) ∧
      (q < 0 → env "a1" + env "b1" * w ^ k ≠ 0) ∧
      (q < 0 → env "a2" + env "b2" * w ^ k ≠ 0) := by
    intro w h
    simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkr, hkn, hkp] at h
    exact ⟨fun hk => h.1.1.1 hk, h.1.1.2, h.1.2.2⟩
  have hDG : ∀ w, (k < 0 → w ≠ 0) →
      (q < 0 → env "a1" + env "b1" * w ^ k ≠ 0) →
      (q < 0 → env "a2" + env "b2" * w ^ k ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.result := by
    intro w hx hu hv
    have htwo : (2 : 𝕜) ≠ 0 := by norm_num
    simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hExp, hkp1, Toolkit.toInt_neg_one, hA, htwo]
    constructor
    · constructor
      · exact fun hk => hx hk
      · exact fun hq => hu (by omega)
    · constructor
      · exact fun hk => hx hk
      · exact fun hq => hv (by omega)
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2.1 (hD w hw).2.2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.result =
        env "c" * w * (env "a1" + env "b1" * w ^ k) ^ (q + 1) *
          (env "a2" + env "b2" * w ^ k) ^ (q + 1) * (env "a1" * env "a2")⁻¹ := by
      intro w
      simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate, eval, hExp, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.body =
        (env "a1" + env "b1" * t ^ k) ^ q * (env "a2" + env "b2" * t ^ k) ^ q *
          (env "c" + env "d" * t ^ (2 * k)) := by
      simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate, eval, hkr, hkn, hkp, hj]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.result) =
        fun w => env "c" * w * (env "a1" + env "b1" * w ^ k) ^ (q + 1) *
          (env "a2" + env "b2" * w ^ k) ^ (q + 1) * (env "a1" * env "a2")⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ k := by
      by_cases hk : k < 0
      · exact Or.inl (ht.1 hk)
      · exact Or.inr (by omega)
    have hu : env "a1" + env "b1" * t ^ k ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases hq : q + 1 < 0
      · exact Or.inl (ht.2.1 (by omega))
      · exact Or.inr (by omega)
    have hv : env "a2" + env "b2" * t ^ k ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases hq : q + 1 < 0
      · exact Or.inl (ht.2.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : env "a1" + env "b1" * t ^ k ≠ 0 ∨ 0 ≤ q := by
      by_cases hq : q < 0
      · exact Or.inl (ht.2.1 hq)
      · exact Or.inr (by omega)
    have hv0 : env "a2" + env "b2" * t ^ k ≠ 0 ∨ 0 ≤ q := by
      by_cases hq : q < 0
      · exact Or.inl (ht.2.2 hq)
      · exact Or.inr (by omega)
    have hkey : (k : 𝕜) * t ^ (k - 1) * t = (k : 𝕜) * t ^ k := by
      rcases em (k = 0) with hk | hk
      · subst hk; simp
      · have h' : t ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hk' : k < 0
          · exact Or.inl (ht.1 hk')
          · exact Or.inr (by omega)
        rw [show t ^ k = t ^ (k - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hU : HasDerivAt (fun w => env "a1" + env "b1" * w ^ k)
        (env "b1" * ((k : 𝕜) * t ^ (k - 1))) t :=
      ((hasDerivAt_zpow k t hx).const_mul (env "b1")).const_add (env "a1")
    have hV : HasDerivAt (fun w => env "a2" + env "b2" * w ^ k)
        (env "b2" * ((k : 𝕜) * t ^ (k - 1))) t :=
      ((hasDerivAt_zpow k t hx).const_mul (env "b2")).const_add (env "a2")
    refine (((((hasDerivAt_id' t).const_mul (env "c")).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hu) hU)).mul
        (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hv) hV)).mul_const _).congr_deriv ?_
    simp [Function.comp_def]
    rw [Toolkit.zpow_add_one_of _ _ hu0, Toolkit.zpow_add_one_of _ _ hv0, Toolkit.zpow_two_mul_eq_mul_self _ _ hx]
    generalize t ^ (k - 1) = R at hkey ⊢
    generalize t ^ k = T at hkey ⊢
    generalize (env "a1" + env "b1" * T) ^ q = P
    generalize (env "a2" + env "b2" * T) ^ q = Q
    rw [hn, hp, hj] at hcoef
    push_cast at hcoef ⊢
    have hAi : (env "a2")⁻¹ * (env "a1")⁻¹ = (env "a1" * env "a2")⁻¹ := by
      rw [mul_inv]
      ring
    rw [hAi]
    rw [mul_inv_eq_iff_eq_mul₀ hA]
    linear_combination
      (env "c" * (q + 1) * P * Q * env "b1" * (env "a2" + env "b2" * T)) * hkey +
      (env "c" * (q + 1) * P * Q * (env "a1" + env "b1" * T) * env "b2") * hkey +
      (env "c" * P * Q * T * (1 + (q + 1) * k)) * hcross -
      (P * Q * T * T) * hcoef

theorem rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.Holds .real :=
  rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.Holds .complex :=
  rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR.Toolkit
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- **1.1.3.3 #8** with `a * c ≠ 0`. -/
theorem rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.conditions rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.body
      rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.result := by
  intro env hc t hF
  have hA : env "a" * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))
      (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hsum : env "n" * (env "p" + env "q" + 2) + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "n")
      (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2))) (.int 1)) (.int 0))
      (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hcoef : env "a" * env "d" * (env "p" + 1) +
      env "b" * env "c" * (env "q" + 1) = 0 := by
    have h := hc (.eq (.app2 .add
      (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int 1)))
      (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int 1))))
      (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate, Defined, eval, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate, Defined, eval, hkq] at h
  have hn : env "n" = (n : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (p : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq : env "q" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkq
  have hkp1 : I.toInt? (env "p" + 1) = some (p + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hkq1 : I.toInt? (env "q" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.body →
      (n < 0 → w ≠ 0) ∧
      (p < 0 → env "a" + env "b" * w ^ n ≠ 0) ∧
      (q < 0 → env "c" + env "d" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate, Defined, eval, hkn, hkp, hkq] at h
    exact ⟨h.1.1, h.1.2, h.2.2⟩
  have hDG : ∀ w, (n < 0 → w ≠ 0) →
      (p < 0 → env "a" + env "b" * w ^ n ≠ 0) →
      (q < 0 → env "c" + env "d" * w ^ n ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.result := by
    intro w hx hu hv
    simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate, Defined, eval, hkn, hkp, hkq, hkp1, hkq1, Toolkit.toInt_neg_one, hA]
    exact ⟨⟨fun hn => hx hn, fun hp => hu (by omega)⟩,
      ⟨fun hn => hx hn, fun hq => hv (by omega)⟩⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2.1 (hD w hw).2.2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.result =
        w * (env "a" + env "b" * w ^ n) ^ (p + 1) *
          (env "c" + env "d" * w ^ n) ^ (q + 1) * (env "a" * env "c")⁻¹ := by
      intro w
      simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate, eval, hkn, hkp, hkq, hkp1, hkq1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.body =
        (env "a" + env "b" * t ^ n) ^ p * (env "c" + env "d" * t ^ n) ^ q := by
      simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate, eval, hkn, hkp, hkq]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.result) =
        fun w => w * (env "a" + env "b" * w ^ n) ^ (p + 1) *
          (env "c" + env "d" * w ^ n) ^ (q + 1) * (env "a" * env "c")⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ n := by
      by_cases h : n < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hu : env "a" + env "b" * t ^ n ≠ 0 ∨ 0 ≤ p + 1 := by
      by_cases h : p + 1 < 0
      · exact Or.inl (ht.2.1 (by omega))
      · exact Or.inr (by omega)
    have hv : env "c" + env "d" * t ^ n ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : env "a" + env "b" * t ^ n ≠ 0 ∨ 0 ≤ p := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hv0 : env "c" + env "d" * t ^ n ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2.2 h)
      · exact Or.inr (by omega)
    have hkey : (n : 𝕜) * t ^ (n - 1) * t = (n : 𝕜) * t ^ n := by
      rcases em (n = 0) with h | h
      · subst h; simp
      · have h' : t ≠ 0 ∨ 0 ≤ n - 1 := by
          by_cases h' : n < 0
          · exact Or.inl (ht.1 h')
          · exact Or.inr (by omega)
        rw [show t ^ n = t ^ (n - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hU : HasDerivAt (fun w => env "a" + env "b" * w ^ n)
        (env "b" * ((n : 𝕜) * t ^ (n - 1))) t :=
      ((hasDerivAt_zpow n t hx).const_mul (env "b")).const_add (env "a")
    have hV : HasDerivAt (fun w => env "c" + env "d" * w ^ n)
        (env "d" * ((n : 𝕜) * t ^ (n - 1))) t :=
      ((hasDerivAt_zpow n t hx).const_mul (env "d")).const_add (env "c")
    refine (((((hasDerivAt_id' t).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hu) hU)).mul
        (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hv) hV)).mul_const _).congr_deriv ?_)
    simp [Function.comp_def]
    rw [Toolkit.zpow_add_one_of _ _ hu0, Toolkit.zpow_add_one_of _ _ hv0]
    generalize t ^ (n - 1) = R at hkey ⊢
    generalize t ^ n = T at hkey ⊢
    generalize (env "a" + env "b" * T) ^ p = P
    generalize (env "c" + env "d" * T) ^ q = Q
    rw [hn] at hsum
    rw [hp, hq] at hsum hcoef
    push_cast at hsum hcoef ⊢
    have hAi : (env "c")⁻¹ * (env "a")⁻¹ = (env "a" * env "c")⁻¹ := by
      rw [mul_inv]
      ring
    rw [hAi]
    rw [mul_inv_eq_iff_eq_mul₀ hA]
    linear_combination
      (P * Q * ((↑p + 1) * env "b" * (env "c" + env "d" * T) +
        (↑q + 1) * env "d" * (env "a" + env "b" * T))) * hkey +
      (P * Q * T * (env "a" * env "d" + env "b" * env "c" + env "b" * env "d" * T)) * hsum -
      (P * Q * (↑n) * T) * hcoef

theorem rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.Holds .real :=
  rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.Holds .complex :=
  rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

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

/-- RUBI 1.1.3.3 #10 when a ≠ 0 -/
def rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:10"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.var "a") (.int (-1))))
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 7080
  description := "RUBI 1.1.3.3 #10 when a ≠ 0"
  provenance := Section01_01_03.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:10" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#10"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.3 #10** with `a ≠ 0`. -/
theorem rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.conditions rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.body
      rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.result := by
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hbc : env "b" * env "c" + -1 * env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq : env "a" * env "d" + -1 * env "b" * env "c" * (env "n" * (env "p" + 1) + 1) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate, Defined, eval, hkp] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  rw [hn, hp] at heq
  have hj : j ≠ 0 := by
    intro h
    apply hbc
    rw [h] at heq
    push_cast at heq
    linear_combination (-1 : 𝕜) * heq
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (q < 0 → env "a" + env "b" * w ^ j ≠ 0) := by
    intro w h
    simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate, Defined, eval, hkn, hkp] at h
    tauto
  have hDG : ∀ w, (j < 0 → w ≠ 0) → (q < 0 → env "a" + env "b" * w ^ j ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.result := by
    intro w h1 h2
    simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate, Defined, eval, hkn, hkp1, Toolkit.toInt_neg_one, ha]
    exact ⟨fun h => h1 h, fun h => h2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.result =
        env "c" * w * (env "a" + env "b" * w ^ j) ^ (q + 1) * (env "a")⁻¹ := by
      intro w
      simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate, eval, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.body =
        (env "a" + env "b" * t ^ j) ^ q * (env "c" + env "d" * t ^ j) := by
      simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate, eval, hkn, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.result) =
        fun w => env "c" * w * (env "a" + env "b" * w ^ j) ^ (q + 1) * (env "a")⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hx1 : t ≠ 0 ∨ 0 ≤ j - 1 := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hu : env "a" + env "b" * t ^ j ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : env "a" + env "b" * t ^ j ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have htj : t ^ j = t ^ (j - 1) * t := by
      rw [← Toolkit.zpow_add_one_of _ _ hx1, sub_add_cancel]
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ j)
        (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")
    refine ((((hasDerivAt_id' t).const_mul (env "c")).mul (HasDerivAt.comp t
      (hasDerivAt_zpow (q + 1) _ hu) hin)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hu0]
    generalize (env "a" + env "b" * t ^ j) ^ q = V
    rw [htj]
    generalize t ^ (j - 1) = T
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ ha]
    linear_combination (-(V * T * t)) * heq

theorem rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.Holds .real :=
  rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.Holds .complex :=
  rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.3 #16** with `a2 b1 + a1 b2 = 0` and `b1 b2 (n (p + 1) + 1) ≠ 0`:
`(a1 + b1 x^(n/2))(a2 + b2 x^(n/2)) = a1 a2 + b1 b2 xⁿ`. -/
theorem rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.conditions rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hn2 : env "non2" = env "n" * 2⁻¹ := by
    have h := hc (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_neg_one] using h
  have hab : env "a2" * env "b1" + env "a1" * env "b2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW : (env "b1" * env "b2" * (env "n" * (env "p" + 1) + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkh : I.toInt? (env "non2") with _ | h
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkh] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkh, hkp] at h
  rcases hkn : I.toInt? (env "n") with _ | nn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkh, hkp, hkn] at h
  have h_h : env "non2" = (h : 𝕜) := (I.toInt?_eq _ _).1 hkh
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have h_n : env "n" = 2 * (h : 𝕜) := by
    rw [← h_h, hn2]; field_simp
  have hnn : nn = 2 * h := by
    have h1 : I.toInt? (env "n") = some (2 * h) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
    rw [hkn] at h1
    exact Option.some.inj h1
  subst hnn
  have eh : I.toInt? (env "n" * 2⁻¹) = some h := by rw [← hn2]; exact hkh
  have e1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have h2ne : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body →
      ((h < 0 → ¬w = 0) ∧ (q < 0 → ¬(env "a1" + env "b1" * w ^ h) = 0)) ∧ (q < 0 → ¬(env "a2" + env "b2" * w ^ h) = 0) := by
    intro w hd
    simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, hkh, hkp, hkn] at hd
    exact ⟨hd.1.1, hd.1.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2⟩, h3⟩ := hBody w hw
    simp [Defined, eval, hkp, eh, Toolkit.toInt_neg_one, h2ne]
    first | exact ⟨⟨h1, h2⟩, h1, h3⟩ | exact ⟨⟨h1, h2⟩, h3⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2⟩, h3⟩ := hBody w hw
    have g2 : q + 1 < 0 → ¬(env "a1" + env "b1" * w ^ h) = 0 := fun hh => h2 (by omega)
    have g3 : q + 1 < 0 → ¬(env "a2" + env "b2" * w ^ h) = 0 := fun hh => h3 (by omega)
    have hW' := hW
    simp only [ne_eq, mul_eq_zero, not_or] at hW'
    simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hkp, eh, e1, Toolkit.toInt_neg_one, h2ne]
    first | exact ⟨⟨⟨h1, g2⟩, h1, g3⟩, hW'⟩ | exact ⟨⟨⟨⟨h1, g2⟩, h1, g3⟩, hW'⟩, hW'⟩ | (trace_state; sorry)
  · simp only [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨hT, hA⟩, hB⟩ := hBody t hF.self_of_nhds
    have hx : t ≠ 0 ∨ 0 ≤ h := by
      by_cases hh : h < 0
      · exact Or.inl (hT hh)
      · exact Or.inr (by omega)
    have hA0 : (env "a1" + env "b1" * t ^ h) ≠ 0 ∨ 0 ≤ q := by
      by_cases hh : q < 0
      · exact Or.inl (hA hh)
      · exact Or.inr (by omega)
    have hB0 : (env "a2" + env "b2" * t ^ h) ≠ 0 ∨ 0 ≤ q := by
      by_cases hh : q < 0
      · exact Or.inl (hB hh)
      · exact Or.inr (by omega)
    have hA1 : (env "a1" + env "b1" * t ^ h) ≠ 0 ∨ 0 ≤ q + 1 := by
      rcases hA0 with hh | hh
      · exact Or.inl hh
      · exact Or.inr (by omega)
    have hB1 : (env "a2" + env "b2" * t ^ h) ≠ 0 ∨ 0 ≤ q + 1 := by
      rcases hB0 with hh | hh
      · exact Or.inl hh
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "a1" + env "b1" * t ^ h) ^ q * (env "a2" + env "b2" * t ^ h) ^ q) t := by
      convert hΦ using 1
      simp [eval, hkp, eh, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body = (env "a1" + env "b1" * t ^ h) ^ q * (env "a2" + env "b2" * t ^ h) ^ q * (env "c" + env "d" * (t ^ h) ^ 2) := by
      simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, eval, hkh, hkp, hkn]
      rw [show (2 * h) = h * 2 by ring, zpow_mul]
      norm_cast
      try simp
    set W := ((env "b1" * env "b2" * (env "n" * (env "p" + 1) + 1)))⁻¹ with hW_def
    have hWW : (env "b1" * env "b2" * (env "n" * (env "p" + 1) + 1)) * W = 1 := by rw [hW_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result) =
        fun w => env "d" * w * (env "a1" + env "b1" * w ^ h) ^ (q + 1) * (env "a2" + env "b2" * w ^ h) ^ (q + 1) * W + (-1 * (env "a1" * env "a2" * env "d" + -1 * env "b1" * env "b2" * env "c" * (env "n" * (env "p" + 1) + 1))) * W * Φ "I1" w := by
      funext w
      simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hkp, eh, e1, Toolkit.toInt_neg_one, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hY := hasDerivAt_zpow h t hx
    have hU1d : HasDerivAt (fun w => (env "a1" + env "b1" * w ^ h)) (env "b1" * ((h : 𝕜) * t ^ (h - 1))) t := (hY.const_mul _).const_add _
    have hU2d : HasDerivAt (fun w => (env "a2" + env "b2" * w ^ h)) (env "b2" * ((h : 𝕜) * t ^ (h - 1))) t := (hY.const_mul _).const_add _
    have hU1p := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hA1) hU1d
    have hU2p := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hB1) hU2d
    have hX : HasDerivAt (fun w => env "d" * w) (env "d" * 1) t := (hasDerivAt_id' t).const_mul _
    refine ((((hX.mul hU1p).mul hU2p).mul_const W).add (hΦ'.const_mul ((-1 * (env "a1" * env "a2" * env "d" + -1 * env "b1" * env "b2" * env "c" * (env "n" * (env "p" + 1) + 1))) * W))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have k1 : (h : 𝕜) * t ^ (h - 1) * t = (h : 𝕜) * t ^ h := by
      rcases em (h = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ h - 1 := by
          by_cases hh : h < 0
          · exact Or.inl (hT hh)
          · exact Or.inr (by omega)
        rw [show t ^ h = t ^ (h - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    rw [Toolkit.zpow_add_one_of _ _ hA0, Toolkit.zpow_add_one_of _ _ hB0]
    generalize (env "a1" + env "b1" * t ^ h) ^ q = U1q
    generalize (env "a2" + env "b2" * t ^ h) ^ q = U2q
    generalize t ^ (h - 1) = T1 at k1 ⊢
    generalize t ^ h = Y at k1 ⊢
    clear_value W
    simp only [h_n, h_p] at hWW ⊢
    push_cast
    linear_combination (U1q * U2q * W * env "d" * ((q : 𝕜) + 1) * (2 * Y * env "b1" * env "b2" + env "a1" * env "b2" + env "a2" * env "b1")) * k1 +
      (U1q * U2q * W * Y * env "d" * ((h : 𝕜) * (q : 𝕜) + (h : 𝕜) + 1)) * hab + (U1q * U2q * (Y ^ 2 * env "d" + env "c")) * hWW

theorem rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.Holds .real := rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.Holds .complex := rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology


/-- rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy with NeQ[d, 0]; NeQ[p, 0] -/
def rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))), ("I2", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "p", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 1)) (.int 0), .int (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 9141
  description := "rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy with NeQ[d, 0]; NeQ[p, 0]"
  provenance := Section01_01_03_03.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:18" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#18"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) [CharZero 𝕜] :
    ReductionHolds I "x" rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.conditions rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.body rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.result rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN3 := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN3
  have hN4 := hc (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN4
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, Defined, eval, hk_n, hk_p] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have e_n1 : I.toInt? (env "n" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have e_p1 : I.toInt? (env "p" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have heq := hc (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at heq
  have hk2 : k = 2 := by
    have hz : ((j * (k - 1) + 1 : ℤ) : 𝕜) = 0 := by push_cast; rw [← h_n, ← h_p]; linear_combination heq
    have hz' : j * (k - 1) = -1 := by have := (Int.cast_eq_zero.mp hz); omega
    have hp0 : k ≠ 0 := by
      intro h0; apply hN4; rw [h_p, h0]; simp
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' hz' with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have em1 : I.toInt? (env "p" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have em1' : I.toInt? (env "p" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hk1 : ¬ (k - 1 < 0) := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, e_n1, e_p1, em1, em1', hk1] at hw ⊢ <;> first | exact hw | exact hw.1.1 | exact ⟨hw.2.1, hw.2.2⟩ | exact ⟨hw.1.1, hw.2.1, hw.2.2⟩ | (simp [em1, em1', hk1] at hw ⊢; tauto) | (simp [em1, em1', hk1]; tauto)
  · filter_upwards [hF] with w hw
    simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, e_n1, e_p1, hN0, hN3, hN4] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto | (trace_state; sorry)
  · simp only [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hw := hF.self_of_nhds
    simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, e_n1, e_p1] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.result) =
        fun w => (((env "b" * (env "d")⁻¹) * Φ "I1" w) + ((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) * (env "d")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, eval, hk_n, hk_p, em1, em1', Toolkit.toInt_neg_one]
    rw [hk2] at *
    simp only [show (2 : ℤ) - 1 = 1 by norm_num, zpow_one] at *
    first | (field_simp; ring) | (trace_state; sorry)

theorem rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.Holds .real := rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.Holds .complex := rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.3 #1: rewriting as the same integral. -/
theorem rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated.conditions
      rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated.body rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated.result
      rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated_holds_real : rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated_holds_complex : rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- With an integer exponent the power `x^n` moves out of the binomials. -/
theorem rubi01_01_03_03Rule002TwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule002TwoBinomialPowersRewriting.conditions rubi01_01_03_03Rule002TwoBinomialPowersRewriting.body rubi01_01_03_03Rule002TwoBinomialPowersRewriting.result rubi01_01_03_03Rule002TwoBinomialPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule002TwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨⟨k, rfl⟩, l, rfl⟩ := hcs
  obtain ⟨⟨hN, hB⟩, -, hD⟩ := hF
  have hn : ∀ x : 𝕜, P.powDefined x n → P.powDefined x (-n) ∧ P.pow x (-n) = (P.pow x n)⁻¹ :=
    fun x h => by simpa using A.mul_int x n (-1) h
  have hf : ∀ (u v x : 𝕜) (j : ℤ), P.powDefined x n → P.powDefined (u + v * P.pow x n) (j : 𝕜) →
      P.powDefined (v + u * P.pow x (-n)) (j : 𝕜) ∧ P.pow (u + v * P.pow x n) (j : 𝕜) =
        P.pow x n ^ j * P.pow (v + u * P.pow x (-n)) (j : 𝕜) := fun u v x j h h' => by
    have h0 := A.ne_zero _ _ h
    have e : u + v * P.pow x n = P.pow x n * (v + u * P.pow x (-n)) := by
      rw [(hn x h).2]
      field_simp
      ring
    have h1 := K.ne_zero _ _ h'
    rw [e] at h1
    exact ⟨K.int_defined _ j (right_ne_zero_of_mul h1), by
      rw [e, K.pow_int, K.pow_int, mul_zpow]⟩
  have he : ∀ x : 𝕜, P.powDefined x n → P.powDefined x (n * (k + l)) ∧
      P.pow x (n * (k + l)) = P.pow x n ^ k * P.pow x n ^ l := fun x h => by
    have := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K A k l 0 (n * (k + l)) h h (by push_cast; ring)
    simpa using this
  refine ⟨⟨⟨hN.mono fun x h => (he x h).1, hN.mono fun x h => (hn x h).1,
    (hN.and hB).mono fun x h => (hf a b x k h.1 h.2).1⟩, hN.mono fun x h => (hn x h).1,
    (hN.and hD).mono fun x h => (hf c d x l h.1 h.2).1⟩, fun Φ hΦ => hΦ.congr_deriv ?_⟩
  have h1 := hN.self_of_nhds
  rw [(he t h1).2, (hf a b t k h1 hB.self_of_nhds).2, (hf c d t l h1 hD.self_of_nhds).2]
  ring

theorem rubi01_01_03_03Rule002TwoBinomialPowersRewriting_holds_real : rubi01_01_03_03Rule002TwoBinomialPowersRewriting.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule002TwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_03Rule002TwoBinomialPowersRewriting_holds_complex : rubi01_01_03_03Rule002TwoBinomialPowersRewriting.HoldsForAllExponents .complex :=
  rubi01_01_03_03Rule002TwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1133c18` with the condition `b ≠ 0`. -/
def rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate : CalculusRule :=
  { rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionCopy with
    id := "integration.rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate"
    conditions := rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionCopy.conditions ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.3 #18: rewriting as another integral. -/
theorem rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate.conditions
      rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate.body
        rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate.result
      rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate, rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * P.pow v n) hd1.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz2 : a + b * W3 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : n * (p + 1) + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate_holds_real : rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate_holds_complex : rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #10: one antiderivative factor, when the remaining integral vanishes. -/
theorem rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.conditions
      rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.body
      rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, ha⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, ?_⟩
  have h := ((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).const_mul (c * a⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  rw [K.pow_add_one p hA0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  linear_combination (U * y) * hrel

theorem rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_real : rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_complex : rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #8: one antiderivative factor, when `n (p + q + 2) + 1 = 0`. -/
theorem rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.conditions
      rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.body
      rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, h1, h2, ⟨ha, hc⟩⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, ?_⟩
  have h := (((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hCi.self_of_nhds)).const_mul ((a * c)⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (-U * V * (y * (a * d + b * c) + y ^ 2 * b * d)) * h1 + (U * V * n * y) * h2

theorem rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_real : rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_complex : rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #5: raising the exponent of `a + b x^n`, when `n (p + q + 1) + 1 = 0`. -/
theorem rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.conditions
      rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.body
      rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.result rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, -, -, ⟨⟨ha, hn0⟩, hp⟩, -⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hC.self_of_nhds)).const_mul (-(a * n * (p + 1))⁻¹)).add
    (h1.const_mul (-(c * q * (a * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_neg_one q hC0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (U * V * (a + b * y) * (c + d * y)) * hrel

theorem rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_real : rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_complex : rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #9: raising the exponent of `a + b x^n`, when `n (p + q + 2) + 1 = 0`. -/
theorem rubi01_01_03_03Rule012TwoBinomialPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule012TwoBinomialPowersReduction.conditions
      rubi01_01_03_03Rule012TwoBinomialPowersReduction.body
      rubi01_01_03_03Rule012TwoBinomialPowersReduction.result rubi01_01_03_03Rule012TwoBinomialPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule012TwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hrel, ha, hp, hr, hn0⟩ := hcs
  replace hrel : b * d * (n * (p + q + 2) + 1) = 0 := by
    rcases hrel with (h | h) | h <;> simp [h]
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (-(b * (a * n * (p + 1) * (b * c + -(a * d)))⁻¹))).add (h1.const_mul
    ((b * c + n * (p + 1) * (b * c + -(a * d))) * (a * n * (p + 1) * (b * c + -(a * d)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs]
  linear_combination (U * V * y * (a + b * y)) * hrel

theorem rubi01_01_03_03Rule012TwoBinomialPowersReduction_holds_real : rubi01_01_03_03Rule012TwoBinomialPowersReduction.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule012TwoBinomialPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_03Rule012TwoBinomialPowersReduction_holds_complex : rubi01_01_03_03Rule012TwoBinomialPowersReduction.HoldsForAllExponents .complex :=
  rubi01_01_03_03Rule012TwoBinomialPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #18: one division step by `c + d x^n`. -/
theorem rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.conditions
      rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.body
      rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.result rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, -, hd, -⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have hC0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hC.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (b * d⁻¹)).add (h2.const_mul (-((b * c + -(a * d)) * d⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_add_neg_one p hA0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  ring

theorem rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_real : rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_complex : rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #11: two binomials in `x^(n / 2)` with product `a1 a2 + b1 b2 x^n`, when the remaining integral
vanishes. -/
theorem rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.conditions
      rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.body
      rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d,
    env "n" = n, env "p" = p, env "non2" = non2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, ha1, ha2⟩ := hcs
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n * 2⁻¹, by field_simp⟩
  have hN2 : 2 * N * 2⁻¹ = N := by field_simp
  simp only [hN2] at *
  obtain ⟨⟨⟨hN, hD⟩, -, hF⟩, -⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hDi
  have hFi := hF.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hFi
  have hy : P.pow t (2 * N) = P.pow t N ^ 2 := by
    have h := (combine t N N 1 hN.self_of_nhds hN.self_of_nhds).2
    rw [show N + N * ((1 : ℤ) : 𝕜) = 2 * N by push_cast; ring] at h
    rw [h, zpow_one, sq]
  refine ⟨by tauto, ?_⟩
  have h := (((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hDi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hFi.self_of_nhds)).const_mul
    (c * (a1 * a2)⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [hy, K.pow_add_one p hD0, K.pow_add_one p hF0]
  generalize P.pow (a1 + b1 * P.pow t N) p = U
  generalize P.pow (a2 + b2 * P.pow t N) p = V
  generalize P.pow t N = y at *
  generalize hzD : a1 + b1 * y = Dz at hD0 ⊢
  generalize hzF : a2 + b2 * y = Fz at hF0 ⊢
  field_simp
  rw [← hzD, ← hzF]
  linear_combination (U * V * y ^ 2) * h2 - (U * V * c * y * (1 + (p + 1) * N)) * h1

theorem rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_real : rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_complex : rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

/-- #16: two binomials in `x^(n / 2)` with product `a1 a2 + b1 b2 x^n`. -/
theorem rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.conditions
      rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body
      rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d,
    env "n" = n, env "p" = p, env "non2" = non2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, -, ⟨hb1, hb2⟩, hs⟩ := hcs
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n * 2⁻¹, by field_simp⟩
  have hN2 : 2 * N * 2⁻¹ = N := by field_simp
  simp only [hN2] at *
  obtain ⟨⟨⟨hN, hD⟩, -, hF⟩, -⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hDi
  have hFi := hF.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hFi
  have hy : P.pow t (2 * N) = P.pow t N ^ 2 := by
    have h := (combine t N N 1 hN.self_of_nhds hN.self_of_nhds).2
    rw [show N + N * ((1 : ℤ) : 𝕜) = 2 * N by push_cast; ring] at h
    rw [h, zpow_one, sq]
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hDi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hFi.self_of_nhds)).const_mul
    (d * (b1 * b2 * (2 * N * (p + 1) + 1))⁻¹)).add (hΦ.const_mul
    ((b1 * b2 * c * (2 * N * (p + 1) + 1) + -(a1 * a2 * d)) * (b1 * b2 * (2 * N * (p + 1) + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [hy, K.pow_add_one p hD0, K.pow_add_one p hF0]
  generalize P.pow (a1 + b1 * P.pow t N) p = U
  generalize P.pow (a2 + b2 * P.pow t N) p = V
  generalize P.pow t N = y at *
  generalize hzD : a1 + b1 * y = Dz at hD0 ⊢
  generalize hzF : a2 + b2 * y = Fz at hF0 ⊢
  generalize hs' : 2 * N * (p + 1) + 1 = s at hs ⊢
  field_simp
  rw [← hzD, ← hzF, ← hs']
  linear_combination (-U * V * d * y * (1 + (p + 1) * N)) * h1

theorem rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real : rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_complex : rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

omit [CharZero 𝕜] in
/-- Release #3: the substitution `u = 1 / x`. -/
theorem rubi01_01_03_03Rule003TwoBinomialPowersSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_03Rule003TwoBinomialPowersSubstitution.conditions rubi01_01_03_03Rule003TwoBinomialPowersSubstitution.body
      rubi01_01_03_03Rule003TwoBinomialPowersSubstitution.result rubi01_01_03_03Rule003TwoBinomialPowersSubstitution.integrals rubi01_01_03_03Rule003TwoBinomialPowersSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule003TwoBinomialPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p, env "q" = q, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, ⟨N, hn⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  simp only [e1, K.pow_int] at *
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hi : t⁻¹ ≠ 0 := inv_ne_zero ht
  have back (k : ℤ) : t⁻¹ ^ (-k) = t ^ k := by rw [inv_zpow, zpow_neg, inv_inv]
  have near {a b p : 𝕜} (h : P.powDefined (a + b * t ^ N) p) :
      ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (a + b * x ^ (-N)) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x ^ (-N)) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul b).const_add a
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using h))
  have hA' := near hA.self_of_nhds
  have hC' := near hC.self_of_nhds
  have i1 := K.defined_intCast_nhds_of_ne_zero hi (-N)
  push_cast at i1
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ 2 = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => pow_ne_zero 2 hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  field_simp

theorem rubi01_01_03_03Rule003TwoBinomialPowersSubstitution_holds_real : rubi01_01_03_03Rule003TwoBinomialPowersSubstitution.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule003TwoBinomialPowersSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_03Rule003TwoBinomialPowersSubstitution_holds_complex : rubi01_01_03_03Rule003TwoBinomialPowersSubstitution.HoldsForAllExponents .complex :=
  rubi01_01_03_03Rule003TwoBinomialPowersSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

theorem rubi01_01_03_03Rule012TwoBinomialPowersReduction_holds_real_integer_exponents : rubi01_01_03_03Rule012TwoBinomialPowersReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_03_03Rule012TwoBinomialPowersReduction.conditions rubi01_01_03_03Rule012TwoBinomialPowersReduction.body rubi01_01_03_03Rule012TwoBinomialPowersReduction.result rubi01_01_03_03Rule012TwoBinomialPowersReduction.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfInTrinomialSupport rubi01_01_03_03Rule012TwoBinomialPowersReduction.result) (rubi01_01_03_03Rule012TwoBinomialPowersReduction.integrals.head!.2)
    (leftFactorOfRightSummandOrOneInTrinomialSupport rubi01_01_03_03Rule012TwoBinomialPowersReduction.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_03Rule012TwoBinomialPowersReduction, Defined, eval, hn] at hh
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_03Rule012TwoBinomialPowersReduction, Defined, eval, hp] at hh
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  rcases hq : FieldInterpretation.real.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_03Rule012TwoBinomialPowersReduction, Defined, eval, hq] at hh
  have eq := (FieldInterpretation.real.toInt?_eq _ _).mp hq
  have hnPred : FieldInterpretation.real.toInt? (env "n" + -1) = some (n + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hnSucc : FieldInterpretation.real.toInt? (env "n" + 1) = some (n + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpPred : FieldInterpretation.real.toInt? (env "p" + -1) = some (p + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpSucc : FieldInterpretation.real.toInt? (env "p" + 1) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpBack : FieldInterpretation.real.toInt? (env "p" + 1 + -1) = some p :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [ep]; ring)
  have hqPred : FieldInterpretation.real.toInt? (env "q" + -1) = some (q + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqSucc : FieldInterpretation.real.toInt? (env "q" + 1) = some (q + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqBack : FieldInterpretation.real.toInt? (env "q" + 1 + -1) = some q :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eq]; ring)
  have cond1 := hcs (rubi01_01_03_03Rule012TwoBinomialPowersReduction.conditions[0]!) (by simp [rubi01_01_03_03Rule012TwoBinomialPowersReduction])
  norm_num [rubi01_01_03_03Rule012TwoBinomialPowersReduction, Condition.Holds, Defined, eval, FieldInterpretation.real, en, ep, eq] at cond1
  replace cond1 : env "b" * env "d" * ((n : ℝ) * (p + q + 2) + 1) = 0 := by
    simpa only [mul_eq_zero, or_assoc] using cond1
  have cond2 := hcs (rubi01_01_03_03Rule012TwoBinomialPowersReduction.conditions[1]!) (by simp [rubi01_01_03_03Rule012TwoBinomialPowersReduction])
  norm_num [rubi01_01_03_03Rule012TwoBinomialPowersReduction, Condition.Holds, Defined, eval, FieldInterpretation.real, en, ep, eq] at cond2
  have cond3 := hcs (rubi01_01_03_03Rule012TwoBinomialPowersReduction.conditions[2]!) (by simp [rubi01_01_03_03Rule012TwoBinomialPowersReduction])
  norm_num [rubi01_01_03_03Rule012TwoBinomialPowersReduction, Condition.Holds, Defined, eval, FieldInterpretation.real, en, ep, eq] at cond3
  have cond4 := hcs (rubi01_01_03_03Rule012TwoBinomialPowersReduction.conditions[3]!) (by simp [rubi01_01_03_03Rule012TwoBinomialPowersReduction])
  norm_num [rubi01_01_03_03Rule012TwoBinomialPowersReduction, Condition.Holds, Defined, eval, FieldInterpretation.real, en, ep, eq] at cond4
  have cond5 := hcs (rubi01_01_03_03Rule012TwoBinomialPowersReduction.conditions[4]!) (by simp [rubi01_01_03_03Rule012TwoBinomialPowersReduction])
  norm_num [rubi01_01_03_03Rule012TwoBinomialPowersReduction, Condition.Holds, Defined, eval, FieldInterpretation.real, en, ep, eq] at cond5
  have h0 := hF.self_of_nhds
  norm_num [rubi01_01_03_03Rule012TwoBinomialPowersReduction, Defined, eval, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_03Rule012TwoBinomialPowersReduction, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, Defined, IsDifferentiable, DerivativeLaws.real, derivativeExpr, eval, Expr.varList, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack]
  all_goals try simp only [en, ep, eq, Int.cast_ne_zero]
  all_goals try solve | grind -ring
  have hnn : n ≠ 0 := by assumption_mod_cast
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  have hV : env "c"+env "d"*t^n ≠ 0 ∨ 0 ≤ q := by grind
  rw [Toolkit.real_zpow_succ_of _ p hU, Toolkit.real_zpow_succ_of _ q hV]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^q = Q
  have hy := Toolkit.real_zpow_add_neg_one_mul t n hnn ht
  rw [← hy]
  field_simp [*]
  linear_combination (norm := ring1) P*Q*(t^(n + -1)*t)*
    (env "a"+env "b"*(t^(n + -1)*t)) * cond1

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction` where the denominators of the result are not zero. -/
def rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate : CalculusRule := {rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction with
  id := rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction.conditions ++ [.ne (.app2 .add (.var "p") (.int 1)) (.int 0)]}

theorem rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate.conditions rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate.body
        rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate.result rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨H1, -, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp2.2, hp3.2]
  refine ⟨⟨H9, hp2.1⟩, ⟨⟨⟨H9, hp2.1⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (H3)) (H4)) (H8)⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (H3)) (H4)) (H8)⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow x n = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate_holds_real : rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate_holds_complex : rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction` where the denominators of the result are not zero. -/
def rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate : CalculusRule := {rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction with
  id := rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction.conditions ++ [.ne (.app2 .add (.var "p") (.int 1)) (.int 0)]}

theorem rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate.body
        rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "non2" = non2, env "p" = p, env "a2" = a2,
      env "b2" = b2, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨rfl, hq1, -, -, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨H11, H12⟩, H13, H14⟩, H15⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := P.pow x (n * 2⁻¹) ^ 2) 2 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := x) (e := n * 2⁻¹ + -1) (r := P.pow x (n * 2⁻¹) * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) (e := p + 1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x (n * 2⁻¹)) p * (-(a2
      * b1) / b2 + b1 * P.pow x (n * 2⁻¹))) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a2 + b2 * P.pow x (n * 2⁻¹)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x (n * 2⁻¹)) p * (a2 + b2 * P.pow x (n * 2⁻¹))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) (e := p + 1 + -1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a2 + b2 * P.pow x (n * 2⁻¹)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x (n * 2⁻¹)) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨H11, hp3.1⟩, H11, hp4.1⟩, ⟨⟨⟨⟨H11, hp3.1⟩, H11, hp4.1⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H5)) (H2)) (H6)) (H9))
          (H10)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H5)) (H2))
          (H6)) (H9)) (H10)⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow x (n * 2⁻¹) = X1 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X2 at *
  generalize P.pow (a2 + b2 * X1) p = X3 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real : rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex : rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_03Rule018BinomialPowerTimesBinomialReduction_holds_complex : rubi01_01_03_03Rule018BinomialPowerTimesBinomialReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule018BinomialPowerTimesBinomialReduction, rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate, rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionCopy]) (by simp)
    rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_03_03Rule018BinomialPowerTimesBinomialReduction_holds_real : rubi01_01_03_03Rule018BinomialPowerTimesBinomialReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule018BinomialPowerTimesBinomialReduction, rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate, rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionCopy]) (by simp)
    rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm_holds_complex_integer_exponents : rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm, rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate]) (by simp)
    rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm_holds_complex : rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm, rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate]) (by simp)
    rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm_holds_real : rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm, rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate]) (by simp)
    rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm_holds_real_integer_exponents : rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm, rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate]) (by simp)
    rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm_holds_complex_integer_exponents : rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a1") (.var "a2")) (.int 0))]
    (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm, rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h2 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h3 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm_holds_complex : rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a1") (.var "a2")) (.int 0))]
    (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm, rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h2 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h3 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm_holds_real : rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a1") (.var "a2")) (.int 0))]
    (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm, rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h2 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h3 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm_holds_real_integer_exponents : rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a1") (.var "a2")) (.int 0))]
    (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm, rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h2 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h3 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy_holds_complex_integer_exponents : rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy, rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy_holds_complex : rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy, rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy_holds_real : rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy, rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy_holds_real_integer_exponents : rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy, rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h5 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_03Rule019TwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy_holds_complex_integer_exponents : rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy, rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate]) (by simp)
    rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy_holds_complex : rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy, rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate]) (by simp)
    rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy_holds_real : rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy, rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate]) (by simp)
    rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy_holds_real_integer_exponents : rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy, rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate]) (by simp)
    rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_03_03Rule007TwoBinomialPowersReduction_holds_complex_integer_exponents : rubi01_01_03_03Rule007TwoBinomialPowersReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction, rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_03Rule007TwoBinomialPowersReduction_holds_complex : rubi01_01_03_03Rule007TwoBinomialPowersReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction, rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_03_03Rule007TwoBinomialPowersReduction_holds_real : rubi01_01_03_03Rule007TwoBinomialPowersReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction, rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_03_03Rule007TwoBinomialPowersReduction_holds_real_integer_exponents : rubi01_01_03_03Rule007TwoBinomialPowersReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction, rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_03Rule007TwoBinomialPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_03_03Rule010TwoBinomialPowersClosedForm_holds_complex_integer_exponents : rubi01_01_03_03Rule010TwoBinomialPowersClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm, rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_03Rule010TwoBinomialPowersClosedForm_holds_complex : rubi01_01_03_03Rule010TwoBinomialPowersClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm, rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_03_03Rule010TwoBinomialPowersClosedForm_holds_real : rubi01_01_03_03Rule010TwoBinomialPowersClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm, rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_03_03Rule010TwoBinomialPowersClosedForm_holds_real_integer_exponents : rubi01_01_03_03Rule010TwoBinomialPowersClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm, rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion.conditions rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion.body rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion.result rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, -, -, -, -, hd⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  replace h1 := h1.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 2 3 (by decide) (by norm_num))
  have p1 := L.shift (e := 1 * 3⁻¹) (-1) 1 h1 rfl (by push_cast; norm_num) rfl
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.pow_ne h1
  have h5 := L.pow_ne p1.1
  refine ⟨⟨⟨Or.inr p1.1, h5⟩, Or.inr p1.1, mul_ne_zero h5 h2⟩, ⟨hd, hd⟩, ?_⟩
  rw [p1.2, zpow_neg_one, zpow_one]
  generalize P.pow (a + b * x ^ 2) (2 * 3⁻¹) = X at *
  field_simp
  ring

theorem rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion_holds_real : rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion_holds_complex : rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Normalize the cubic substitution using `B / (B²)^(1/3)` for the nonzero
coefficient `B`, so no power is taken of a negative base. The logarithms
are continued with absolute values. -/
def rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm with
  id := "integration.rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm"
  result := (.app2 .mul (.pow (.app2 .mul (.var "c") (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.int (-1))) (.app2 .add (.app2 .mul (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1))) (.app1 .arctan (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int 2) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))))) (.app2 .add (.app2 .mul (.pow (.int 6) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.int 3))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))))))))))
  description := "Normalized cubic-binomial antiderivative with real logarithms of absolute values" }

def rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = c = d = 1`, `b = 2`, at `x = 0`. -/
theorem rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm.heads rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm.conditions rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm.body rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm, rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p1 := fun u => (real_with_heads_pow_defined_thirds E u).1
  have p2 := fun u => (real_with_heads_pow_defined_thirds E u).2.1
  have p3 := fun u => (real_with_heads_pow_defined_thirds E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have lr : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).ln u = Real.log u := fun _ => rfl
  have ld : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).lnDefined u ↔ 0 < u := fun _ => Iff.rfl
  have rootTwo (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rootTwoDefined (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real]
  simp only [one_third_int_or_iff, or_iff_of_two_thirds_not_int, inv_three_int_or_iff, pr, p1, p2, p3, ar, ad, realWithHeads_lt, lr, ld, rootTwo, rootTwoDefined, true_and, and_true] at hc hF ⊢
  obtain ⟨det0, a0, _, c0, _⟩ := hc
  have KBase0 : (b * c - a * d) * c⁻¹ ≠ 0 := by
    apply mul_ne_zero _ (inv_ne_zero c0)
    simpa only [sub_eq_add_neg, neg_one_mul, neg_mul, one_mul] using det0
  simp only [neg_one_mul, neg_mul, show -(1 * (a * d)) = -(a * d) by rw [one_mul], ← sub_eq_add_neg] at ⊢
  generalize eB : (b * c - a * d) * c⁻¹ = B at *
  have BC : B * c = b * c - a * d := by rw [← eB, mul_assoc, inv_mul_cancel₀ c0, mul_one]
  have B0 : B ≠ 0 := KBase0
  have B2 : 0 < B ^ 2 := sq_pos_of_ne_zero B0
  obtain ⟨A3, _, _, A0, _⟩ := rpow_thirds B2
  let A := (B ^ 2) ^ (1 * 3⁻¹ : ℝ)
  have k0' : B * A⁻¹ ≠ 0 := mul_ne_zero B0 (inv_ne_zero A0.ne')
  have hA : A ^ 3 = B ^ 2 := A3
  have k3' : (B * A⁻¹) ^ 3 = B := by
    rw [mul_pow, inv_pow, hA]
    field_simp [B0]
  generalize (B * ((B ^ 2) ^ (1 * 3⁻¹ : ℝ))⁻¹) = k at *
  have k0 : k ≠ 0 := k0'
  have k3 : k ^ 3 = B := k3'
  have kc : k ^ 3 * c = b * c - a * d := by rw [k3, BC]
  let W (v : ℝ) := (a + b * v ^ 3) ^ (1 * 3⁻¹ : ℝ)
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 3 ∧ c + d * v ^ 3 ≠ 0 := hF.mono fun v h => by
    simp only [ne_eq, mul_eq_zero, not_or] at h
    tauto
  have factor (v : ℝ) (hw : W v ^ 3 = a + b * v ^ 3) :
      c * (W v ^ 3 - k ^ 3 * v ^ 3) = a * (c + d * v ^ 3) := by
    linear_combination c * hw - v ^ 3 * kc
  have rad (v : ℝ) (hw : W v ^ 3 = a + b * v ^ 3) (hv : c + d * v ^ 3 ≠ 0) :
      W v ^ 3 - k ^ 3 * v ^ 3 ≠ 0 := by
    intro z
    apply mul_ne_zero a0 hv
    rw [← factor v hw, z, mul_zero]
  obtain ⟨htQ, htJ⟩ := hF'.self_of_nhds
  have slopes (v : ℝ) (hQ : 0 < a + b * v ^ 3) (hJ : c + d * v ^ 3 ≠ 0) :=
    let H := hasDerivAt_cubic_cube_root hQ
    cubic_binomial_substitution_slopes (W := W) (x := v) H.2.1 H.2.2
      (by change W v ^ 2 * (b * v ^ 2 / W v ^ 2) = _; field_simp [show W v ≠ 0 from H.1.ne'])
      H.1.ne' (rad v H.2.1 hJ)
  have H := hasDerivAt_cubic_cube_root htQ
  have hS := slopes t htQ htJ
  refine ⟨_, _, hS.2.2.1.const_mul (c * k)⁻¹, ?_, ?_⟩
  · change 1 * (W t * (c + d * t ^ 3))⁻¹ =
      (c * k)⁻¹ * (k * a / (W t * (W t ^ 3 - k ^ 3 * t ^ 3)))
    rw [one_mul]
    have w0 : W t ≠ 0 := H.1.ne'
    have z0 := rad t H.2.1 htJ
    have e := factor t H.2.1
    generalize W t ^ 3 - k ^ 3 * t ^ 3 = z at z0 e ⊢
    generalize c + d * t ^ 3 = J at htJ e ⊢
    field_simp [w0, htJ, z0, k0, c0]
    linear_combination e
  · filter_upwards [hF'] with v ⟨hQ, hJ⟩
    have hW : 0 < W v := Real.rpow_pos_of_pos hQ _
    have R0 : √(3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have S := slopes v hQ hJ
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | assumption | positivity |
        (first | simpa only [neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg, W] using S.1 |
                 simpa only [neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg, W] using S.2.1)
    · simp only [sub_eq_add_neg, neg_one_mul, neg_mul, one_mul, W]

end OSR.Rubi
