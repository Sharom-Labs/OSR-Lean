module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules001To088AndUnreleasedRules129To137AndVersion4_16Rules001To128
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To118
public import OSR.Rubi.Chapter01.Section01_02_01_04.StatedRules001To041
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules001To058
public import OSR.Toolkit.General
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.TrinomialProducts
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_02_01_01.RuleLemmas
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate : CalculusRule := {rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting with
  id := rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting.id ++ "Nondegenerate", conditions := [.eq (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .int (.var "p")] ++ [.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0))]}

def rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate : CalculusRule := {rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting with
  id := rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.id ++ "Nondegenerate", conditions := [.eq (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .int (.var "p")] ++ [.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0))]}

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting_result_defined_only_if (I : FieldInterpretation K) (env : String → K) :
    Defined I env rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting.result → env "c" ≠ 0 ∨ env "p" = 0 :=
  rubi01_02_01_01Rule001QuadraticPowerRewriting_result_defined_only_if I env

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_result_defined_only_if (I : FieldInterpretation K) (env : String → K) :
    Defined I env rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting.result → env "c" ≠ 0 ∨ env "p" = 0 :=
  rubi01_02_01_01Rule001QuadraticPowerRewriting_result_defined_only_if I env

theorem rubi01_02_01_04Rule001TwoQuadraticPowersRewriting_result_defined_only_if (I : FieldInterpretation K) (env : String → K) :
    Defined I env rubi01_02_01_04Rule001TwoQuadraticPowersRewriting.result → env "c" ≠ 0 ∨ env "p" = 0 :=
  rubi01_02_01_01Rule001QuadraticPowerRewriting_result_defined_only_if I env

theorem rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting_result_defined_only_if (I : FieldInterpretation K) (env : String → K) :
    Defined I env rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting.result → env "c" ≠ 0 ∨ env "p" = 0 :=
  rubi01_02_01_01Rule001QuadraticPowerRewriting_result_defined_only_if I env

theorem rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_weightedRecurrenceStep [CharZero K] (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.conditions rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.body rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.integrals[0].2 _root_.OSR.Toolkit.reciprocalOfCPowerP := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate,rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,Condition.Holds] at rel
  have guard := gs rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate,rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,Condition.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate,rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hm] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate,rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hm,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate,rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hm,hp,hq] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  project [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate,rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hm,hp,hq,dblp] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  obtain ⟨neg,nz,shift,val⟩ := quadratic_zpow_eq_square_of_discriminant_zero (env "a") (env "b") (env "c") z jp (by linear_combination rel) branch (by grind)
  grind

theorem rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfCPowerP) (by decide) (rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.Holds .complex := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfCPowerP) (by decide) (rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_result_defined_only_if (I : FieldInterpretation K) (env : String → K) :
    Defined I env rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.result → env "c" ≠ 0 ∨ env "p" = 0 :=
  rubi01_02_01_01Rule001QuadraticPowerRewriting_result_defined_only_if I env

theorem rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_weightedRecurrenceStep [CharZero K] (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.conditions rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.integrals[0].2 _root_.OSR.Toolkit.reciprocalOfCPowerP := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate,rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,Condition.Holds] at rel
  have guard := gs rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate,rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,Condition.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate,rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hm] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate,rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hm,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate,rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hm,hp,hq] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  project [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate,rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hm,hp,hq,dblp] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  obtain ⟨neg,nz,shift,val⟩ := quadratic_zpow_eq_square_of_discriminant_zero (env "a") (env "b") (env "c") z jp (by linear_combination rel) branch (by grind)
  grind

theorem rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfCPowerP) (by decide) (rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.Holds .complex := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfCPowerP) (by decide) (rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_weightedRecurrenceStep _)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "c")) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")) (.var "e")) (.var "q"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.var "e")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.var "h")) (.var "f")) (.var "q"))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 3))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "c", "d", "e", "f", "g", "h", "p", "q"]
  conditions := [.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "q") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12144
  description := "RUBI 1.2.1.6 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:17" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#17"

/-- integration.rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06 with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "p")) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "h")) (.var "p")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.var "x"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "p")) (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "q", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0)]
  priority := 12166
  description := "RUBI 1.2.1.6 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:22" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#22"

/-- integration.rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "h")) (.var "e")) (.var "p")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "h")) (.var "p")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.var "c")) (.var "e")) (.var "p")) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "c", "d", "e", "f", "g", "h", "q", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0)]
  priority := 12109
  description := "RUBI 1.2.1.6 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:23" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#23"

/-- rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewriting with NeQ[a, 0]; NeQ[c, 0] (numerically checked) -/
def rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "m") (.var "p")))))]
  independent := ["a", "c", "d", "f", "g", "h", "p", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0),
    .int (.var "m"),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 9010
  description := "rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewriting with NeQ[a, 0]; NeQ[c, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:8" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#8"

/-- rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting with NeQ[a, 0]; NeQ[c, 0] (numerically checked) -/
def rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "m") (.var "p")))))]
  independent := ["a", "b", "c", "d", "f", "g", "h", "p", "m"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.var "h"))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0),
    .int (.var "m"),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 9024
  description := "rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting with NeQ[a, 0]; NeQ[c, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:7" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#7"

/-- rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting with NeQ[a, 0]; NeQ[c, 0] (numerically checked) -/
def rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "m") (.var "p")))))]
  independent := ["a", "c", "d", "e", "f", "g", "h", "p", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "e")) (.var "g")) (.var "h"))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0),
    .int (.var "m"),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 9033
  description := "rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting with NeQ[a, 0]; NeQ[c, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:6" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#6"

/-- rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewriting with NeQ[a, 0]; NeQ[c, 0] (numerically checked) -/
def rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "m") (.var "p")))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "p", "m"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.var "h"))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "e")) (.var "g")) (.var "h"))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0),
    .int (.var "m"),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 9066
  description := "rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewriting with NeQ[a, 0]; NeQ[c, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:5" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#5"

/-- rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting with NeQ[e, 0]; NeQ[f, 0] (numerically checked) -/
def rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.var "q")))))]
  independent := ["a", "c", "e", "f", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "e") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "f") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 9082
  description := "rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting with NeQ[e, 0]; NeQ[f, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:10" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#10"

/-- rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewriting with NeQ[e, 0]; NeQ[f, 0] (numerically checked) -/
def rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "p")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.var "q")))))]
  independent := ["a", "b", "c", "e", "f", "q", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "f"))) (.app2 .mul (.var "a") (.pow (.var "f") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 9113
  description := "rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewriting with NeQ[e, 0]; NeQ[f, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:9" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#9"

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

set_option maxHeartbeats 1000000 in
theorem rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.conditions rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.body
    rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.result rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "e") ^ 2 + (((-4) * env "d") * env "f") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate])
  have hn3_1 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_3 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  rcases hkk : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hb2 : 0 < k := by
    have h := hc (.gt (.var "q") (.int 0)) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate])
    have h' : (0 : ℝ) < ((k : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkk]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hltk : k < 1 → k < 0 := by omega
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "q" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "q" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.body →
      (m < 0 → (env "a" + (env "c" * (w) ^ 2)) ≠ 0) ∧
          (k < 0 → ((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, emm1, emmk1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkk, emm1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn0 hn3_1 hn3_2 hn3_3 ⊢
    tauto
  · simp only [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" + (env "c" * (t) ^ 2))) ^ (m + 1) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1)) *
        ((((((env "g" * env "c") * env "d") * ((2 * env "p") + 3)) +
        (((((-1) * env "a") * env "h") * env "e") * env "q")) +
        (((((env "g" * env "c") * env "e") * (((2 * env "p") + env "q") + 3)) +
        ((((((-1) * env "a") * 2) * env "h") * env "f") * env "q")) * t)) +
        ((((env "g" * env "c") * env "f") * (((2 * env "p") + (2 * env "q")) + 3)) *
        (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emm1, emmk1, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.result) =
            fun w => (((((env "a" * env "h") + ((((-1) * env "g") * env "c") * w)) *
            ((env "a" + (env "c" * (w) ^ 2))) ^ (m + 1)) *
            (((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2))) ^ (k)) *
            ((((2 * env "a") * env "c") * (env "p" + 1)))⁻¹) +
            (2 * ((((4 * env "a") * env "c") * (env "p" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkk, emm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.body =
        (((env "a" + (env "c" * (t) ^ 2))) ^ (m) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) * (env "g" + (env "h" * t)) := by
      simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((env "a" *
        env "h"))).add ((hasDerivAt_const t ((((-1) * env "g") *
        env "c"))).mul (hasDerivAt_id' t))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k) _ (hdzk (k) (by omega))) (((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "f")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((((2 * env "a") * env "c") * (env "p" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3_3c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_3
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb2 (by omega)
      · have hdmm : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "c" * (t) ^ 2))) ^ m =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ k =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 1) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 2) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        generalize (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.conditions rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.body
    rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.result rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "e") ^ 2 + (((-4) * env "d") * env "f") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate])
  have hn3_1 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_3 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  rcases hkk : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hb2 : 0 < k := by
    have h := hc (.gt (.var "q") (.int 0)) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkk, Complex.ext_iff] at h
    have h' : (0 : ℝ) < ((k : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hltk : k < 1 → k < 0 := by omega
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "q" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "q" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.body →
      (m < 0 → (env "a" + (env "c" * (w) ^ 2)) ≠ 0) ∧
          (k < 0 → ((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, emm1, emmk1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkk, emm1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn0 hn3_1 hn3_2 hn3_3 ⊢
    tauto
  · simp only [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" + (env "c" * (t) ^ 2))) ^ (m + 1) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1)) *
        ((((((env "g" * env "c") * env "d") * ((2 * env "p") + 3)) +
        (((((-1) * env "a") * env "h") * env "e") * env "q")) +
        (((((env "g" * env "c") * env "e") * (((2 * env "p") + env "q") + 3)) +
        ((((((-1) * env "a") * 2) * env "h") * env "f") * env "q")) * t)) +
        ((((env "g" * env "c") * env "f") * (((2 * env "p") + (2 * env "q")) + 3)) *
        (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, emm1, emmk1, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.result) =
            fun w => (((((env "a" * env "h") + ((((-1) * env "g") * env "c") * w)) *
            ((env "a" + (env "c" * (w) ^ 2))) ^ (m + 1)) *
            (((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2))) ^ (k)) *
            ((((2 * env "a") * env "c") * (env "p" + 1)))⁻¹) +
            (2 * ((((4 * env "a") * env "c") * (env "p" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkk, emm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.body =
        (((env "a" + (env "c" * (t) ^ 2))) ^ (m) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) * (env "g" + (env "h" * t)) := by
      simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((env "a" *
        env "h"))).add ((hasDerivAt_const t ((((-1) * env "g") *
        env "c"))).mul (hasDerivAt_id' t))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k) _ (hdzk (k) (by omega))) (((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "f")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((((2 * env "a") * env "c") * (env "p" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3_3c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_3
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb2 (by omega)
      · have hdmm : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "c" * (t) ^ 2))) ^ m =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ k =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 1) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 2) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        generalize (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_real_integer_exponents : rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.conditions rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body
    rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.result rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.integrals
  intro env hc t hF
  have ivl4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hn1 : (env "e") ^ 2 + (((-4) * env "d") * env "f") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hn3 : (env "p" + env "q") + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hn4_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_2 : (env "p" + env "q") + 1 ≠ 0 := by
    have h := hc4
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  rcases hkk : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h
  have hb2 : 0 < m := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "q" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "q" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) ∧
          (k < 0 → ((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkk, emmm1, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emk1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn0 hn1 hn3 hn4_1 hn4_2 ⊢
    try tauto
  · simp only [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m -
        1) * (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) *
        (((((env "h" * env "p") * ((env "b" * env "d") + (((-1) * env "a") * env "e"))) +
        ((env "a" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) +
        (((((2 * env "h") * env "p") * ((env "c" * env "d") + (((-1) * env "a") * env "f"))) +
        ((env "b" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) * t)) +
        ((((env "h" * env "p") * ((env "c" * env "e") + (((-1) * env "b") * env "f"))) +
        ((env "c" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkk, emmm1, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.result) =
            fun w => (((env "h" * (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (m)) *
            (((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2))) ^ (k + 1)) *
            (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) +
            ((-1) * (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body =
        ((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) * (env "g" + (env "h" * t)) := by
      simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "h")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "f")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn3
    have hn4_2c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn4_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb2 (by omega)
      · subst hm0
        exact absurd hb2 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ k =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 1) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 2) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        generalize (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) = Pk
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_complex_integer_exponents : rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.conditions rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body
    rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.result rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.integrals
  intro env hc t hF
  have ivl4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hn1 : (env "e") ^ 2 + (((-4) * env "d") * env "f") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hn3 : (env "p" + env "q") + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hn4_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_2 : (env "p" + env "q") + 1 ≠ 0 := by
    have h := hc4
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  rcases hkk : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h
  have hb2 : 0 < m := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "q" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "q" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) ∧
          (k < 0 → ((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkk, emmm1, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emk1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn0 hn1 hn3 hn4_1 hn4_2 ⊢
    try tauto
  · simp only [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m -
        1) * (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) *
        (((((env "h" * env "p") * ((env "b" * env "d") + (((-1) * env "a") * env "e"))) +
        ((env "a" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) +
        (((((2 * env "h") * env "p") * ((env "c" * env "d") + (((-1) * env "a") * env "f"))) +
        ((env "b" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) * t)) +
        ((((env "h" * env "p") * ((env "c" * env "e") + (((-1) * env "b") * env "f"))) +
        ((env "c" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkk, emmm1, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.result) =
            fun w => (((env "h" * (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (m)) *
            (((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2))) ^ (k + 1)) *
            (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) +
            ((-1) * (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body =
        ((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) * (env "g" + (env "h" * t)) := by
      simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "h")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "f")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn3
    have hn4_2c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn4_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb2 (by omega)
      · subst hm0
        exact absurd hb2 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ k =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 1) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 2) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        generalize (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) = Pk
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.conditions rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.body
    rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.result rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.integrals
  intro env hc t hF
  have ivl4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hn0 : (env "e") ^ 2 + (((-4) * env "d") * env "f") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate])
  have hn2 : (env "p" + env "q") + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate])
  have hn3_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : (env "p" + env "q") + 1 ≠ 0 := by
    have h := hc3
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  rcases hkk : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h
  have hb1 : 0 < m := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate])
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "q" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "q" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.body →
      (m < 0 → (env "a" + (env "c" * (w) ^ 2)) ≠ 0) ∧
          (k < 0 → ((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkk, emmm1, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emk1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn0 hn2 hn3_1 hn3_2 ⊢
    try tauto
  · simp only [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) *
        ((((((env "a" * env "h") * env "e") * env "p") +
        ((((-1) * env "a") * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) +
        (((((-2) * env "h") * env "p") * ((env "c" * env "d") + (((-1) * env "a") * env "f"))) *
        t)) + (((-1) *
        ((((env "h" * env "c") * env "e") * env "p") +
        ((env "c" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1)))) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkk, emmm1, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.result) =
            fun w => (((env "h" * ((env "a" + (env "c" * (w) ^ 2))) ^ (m)) *
            (((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2))) ^ (k + 1)) *
            (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) +
            (1 * (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.body =
        (((env "a" + (env "c" * (t) ^ 2))) ^ (m) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) * (env "g" + (env "h" * t)) := by
      simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "h")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "f")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn2c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn2
    have hn3_2c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "c" * (t) ^ 2))) ^ m =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "c" * (t) ^ 2))) ^ m =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ k =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 1) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 2) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        generalize (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) = Pk
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.conditions rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.body
    rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.result rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.integrals
  intro env hc t hF
  have ivl4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hn0 : (env "e") ^ 2 + (((-4) * env "d") * env "f") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate])
  have hn2 : (env "p" + env "q") + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate])
  have hn3_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : (env "p" + env "q") + 1 ≠ 0 := by
    have h := hc3
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  rcases hkk : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h
  have hb1 : 0 < m := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "q" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "q" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.body →
      (m < 0 → (env "a" + (env "c" * (w) ^ 2)) ≠ 0) ∧
          (k < 0 → ((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkk, emmm1, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emk1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn0 hn2 hn3_1 hn3_2 ⊢
    try tauto
  · simp only [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) *
        ((((((env "a" * env "h") * env "e") * env "p") +
        ((((-1) * env "a") * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) +
        (((((-2) * env "h") * env "p") * ((env "c" * env "d") + (((-1) * env "a") * env "f"))) *
        t)) + (((-1) *
        ((((env "h" * env "c") * env "e") * env "p") +
        ((env "c" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1)))) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkk, emmm1, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.result) =
            fun w => (((env "h" * ((env "a" + (env "c" * (w) ^ 2))) ^ (m)) *
            (((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2))) ^ (k + 1)) *
            (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) +
            (1 * (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.body =
        (((env "a" + (env "c" * (t) ^ 2))) ^ (m) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) * (env "g" + (env "h" * t)) := by
      simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "h")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "f")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn2c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn2
    have hn3_2c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "c" * (t) ^ 2))) ^ m =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "c" * (t) ^ 2))) ^ m =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ k =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 1) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 2) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        generalize (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) = Pk
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.6 #5** with `a ≠ 0` and `c ≠ 0`: `(g + h x) (d + e x + f x^2)` is `(d g/a + f h x/c) (a + b x + c x^2)`. -/
theorem rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.conditions rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.body rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.result rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.integrals := by
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "a"*env "h"^2 - env "b"*env "g"*env "h" + env "c"*env "g"^2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.var "h"))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have h2 : env "a"^2*env "f"*env "h"^2 - env "a"*env "c"*env "e"*env "g"*env "h" + env "c"^2*env "d"*env "g"^2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "e")) (.var "g")) (.var "h"))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have hai : env "a" * (env "a")⁻¹ = 1 := mul_inv_cancel₀ ha
  have hci : env "c" * (env "c")⁻¹ = 1 := mul_inv_cancel₀ hc0
  have hQ : ∀ w : 𝕜, (env "g" + env "h"*w) * (env "d" + env "e"*w + env "f"*w^2) = (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) * (env "a" + env "b"*w + env "c"*w^2) := fun w => by
    by_cases hh : env "h" = 0
    · have hg2 : env "c" * env "g" ^ 2 = 0 := by rw [hh] at h1; linear_combination h1
      have hg : env "g" = 0 := by simpa [hc0] using hg2
      rw [hh, hg]; ring
    · have hK : env "a" * env "c" * (env "a" * env "h" ^ 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero ha hc0) (mul_ne_zero ha (pow_ne_zero 2 hh))
      have hE : env "a" * env "c" * (env "a" * env "h" ^ 2) * ((env "g" + env "h"*w) * (env "d" + env "e"*w + env "f"*w^2) - (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) * (env "a" + env "b"*w + env "c"*w^2)) = 0 := by
        linear_combination (env "a"*env "c"*env "d"*env "h"*w + w^2*(env "a"*env "c"*env "e"*env "h" - env "c"^2*env "d"*env "g")) * h1 + (-env "a"*env "h"*w + w^2*(-env "b"*env "h" + env "c"*env "g")) * h2 + (-env "a"*env "c"*env "d"*env "g"*env "h"^2*(env "a" + env "b"*w + env "c"*w^2)) * hai + (-env "a"^2*env "f"*env "h"^3*w*(env "a" + env "b"*w + env "c"*w^2)) * hci
      exact sub_eq_zero.1 ((mul_eq_zero.1 hE).resolve_left hK)
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "m" + env "p") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.body →
      (k < 0 → (env "g" + env "h"*w) ≠ 0) ∧ (q < 0 → (env "a" + env "b"*w + env "c"*w^2) ≠ 0) ∧ (k < 0 → (env "d" + env "e"*w + env "f"*w^2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have hR : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.body →
      (k < 0 → (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) ≠ 0) ∧ (k + q < 0 → (env "a" + env "b"*w + env "c"*w^2) ≠ 0) := by
    intro w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    refine ⟨fun hk hQ0 => mul_ne_zero (h1' hk) (h3' hk) (by rw [hQ w, hQ0, zero_mul]), fun hkq hA0 => ?_⟩
    by_cases hq : q < 0
    · exact h2' hq hA0
    · exact mul_ne_zero (h1' (by omega)) (h3' (by omega)) (by rw [hQ w, hA0, mul_zero])
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hr1, hr2⟩ := hR w hw
    simp [Defined, eval, hkm, hkmp, Toolkit.toInt_neg_one, Toolkit.toInt_two, ha, hc0]
    first | exact ⟨hr1, hr2⟩ | exact ⟨hr2, hr1⟩ | tauto
  · exact Eventually.of_forall fun w => by simp [rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have hz : (env "a" + env "b"*t + env "c"*t^2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hA0 : (env "a" + env "b"*t + env "c"*t^2) = 0
      · have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.1 (by omega) hA0
        have hk : 0 ≤ k := by
          by_contra hk
          exact mul_ne_zero (ht.1 (by omega)) (ht.2.2 (by omega)) (by rw [hQ t, hA0, mul_zero])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hA0
    have e1 : (env "g" + env "h"*t) ^ k * (env "d" + env "e"*t + env "f"*t^2) ^ k = (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * t * (env "c")⁻¹) ^ k * (env "a" + env "b"*t + env "c"*t^2) ^ k := by
      rw [← mul_zpow, ← mul_zpow, hQ t]
    have e2 : (env "a" + env "b"*t + env "c"*t^2) ^ (k + q) = (env "a" + env "b"*t + env "c"*t^2) ^ k * (env "a" + env "b"*t + env "c"*t^2) ^ q := zpow_add' hz
    simp [rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate, eval, hkm, hkp, hkmp, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    rw [e2]
    linear_combination (-(env "a" + env "b"*t + env "c"*t^2) ^ q) * e1

theorem rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.Holds .real :=
  rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.Holds .complex :=
  rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- **1.2.1.6 #6** with `a ≠ 0` and `c ≠ 0`: `(g + h x) (d + e x + f x^2)` is `(d g/a + f h x/c) (a + c x^2)`. -/
theorem rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.body rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.result rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "a"*env "h"^2 + env "c"*env "g"^2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have h2 : env "a"^2*env "f"*env "h"^2 - env "a"*env "c"*env "e"*env "g"*env "h" + env "c"^2*env "d"*env "g"^2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "e")) (.var "g")) (.var "h"))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have hai : env "a" * (env "a")⁻¹ = 1 := mul_inv_cancel₀ ha
  have hci : env "c" * (env "c")⁻¹ = 1 := mul_inv_cancel₀ hc0
  have hQ : ∀ w : 𝕜, (env "g" + env "h"*w) * (env "d" + env "e"*w + env "f"*w^2) = (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) * (env "a" + env "c"*w^2) := fun w => by
    by_cases hh : env "h" = 0
    · have hg2 : env "c" * env "g" ^ 2 = 0 := by rw [hh] at h1; linear_combination h1
      have hg : env "g" = 0 := by simpa [hc0] using hg2
      rw [hh, hg]; ring
    · have hK : env "a" * env "c" * (env "a" * env "h" ^ 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero ha hc0) (mul_ne_zero ha (pow_ne_zero 2 hh))
      have hE : env "a" * env "c" * (env "a" * env "h" ^ 2) * ((env "g" + env "h"*w) * (env "d" + env "e"*w + env "f"*w^2) - (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) * (env "a" + env "c"*w^2)) = 0 := by
        linear_combination (env "a"*env "c"*env "d"*env "h"*w + w^2*(env "a"*env "c"*env "e"*env "h" - env "c"^2*env "d"*env "g")) * h1 + (-env "a"*env "h"*w + env "c"*env "g"*w^2) * h2 + (-env "a"*env "c"*env "d"*env "g"*env "h"^2*(env "a" + env "c"*w^2)) * hai + (-env "a"^2*env "f"*env "h"^3*w*(env "a" + env "c"*w^2)) * hci
      exact sub_eq_zero.1 ((mul_eq_zero.1 hE).resolve_left hK)
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "m" + env "p") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.body →
      (k < 0 → (env "g" + env "h"*w) ≠ 0) ∧ (q < 0 → (env "a" + env "c"*w^2) ≠ 0) ∧ (k < 0 → (env "d" + env "e"*w + env "f"*w^2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have hR : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.body →
      (k < 0 → (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) ≠ 0) ∧ (k + q < 0 → (env "a" + env "c"*w^2) ≠ 0) := by
    intro w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    refine ⟨fun hk hQ0 => mul_ne_zero (h1' hk) (h3' hk) (by rw [hQ w, hQ0, zero_mul]), fun hkq hA0 => ?_⟩
    by_cases hq : q < 0
    · exact h2' hq hA0
    · exact mul_ne_zero (h1' (by omega)) (h3' (by omega)) (by rw [hQ w, hA0, mul_zero])
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hr1, hr2⟩ := hR w hw
    simp [Defined, eval, hkm, hkmp, Toolkit.toInt_neg_one, Toolkit.toInt_two, ha, hc0]
    first | exact ⟨hr1, hr2⟩ | exact ⟨hr2, hr1⟩ | tauto
  · exact Eventually.of_forall fun w => by simp [rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have hz : (env "a" + env "c"*t^2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hA0 : (env "a" + env "c"*t^2) = 0
      · have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.1 (by omega) hA0
        have hk : 0 ≤ k := by
          by_contra hk
          exact mul_ne_zero (ht.1 (by omega)) (ht.2.2 (by omega)) (by rw [hQ t, hA0, mul_zero])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hA0
    have e1 : (env "g" + env "h"*t) ^ k * (env "d" + env "e"*t + env "f"*t^2) ^ k = (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * t * (env "c")⁻¹) ^ k * (env "a" + env "c"*t^2) ^ k := by
      rw [← mul_zpow, ← mul_zpow, hQ t]
    have e2 : (env "a" + env "c"*t^2) ^ (k + q) = (env "a" + env "c"*t^2) ^ k * (env "a" + env "c"*t^2) ^ q := zpow_add' hz
    simp [rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, eval, hkm, hkp, hkmp, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    rw [e2]
    linear_combination (-(env "a" + env "c"*t^2) ^ q) * e1

theorem rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.Holds .real :=
  rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.Holds .complex :=
  rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- **1.2.1.6 #7** with `a ≠ 0` and `c ≠ 0`: `(g + h x) (d + f x^2)` is `(d g/a + f h x/c) (a + b x + c x^2)`. -/
theorem rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.conditions rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.result rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.integrals := by
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "a"*env "h"^2 - env "b"*env "g"*env "h" + env "c"*env "g"^2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.var "h"))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have h2 : env "a"^2*env "f"*env "h"^2 + env "c"^2*env "d"*env "g"^2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have hai : env "a" * (env "a")⁻¹ = 1 := mul_inv_cancel₀ ha
  have hci : env "c" * (env "c")⁻¹ = 1 := mul_inv_cancel₀ hc0
  have hQ : ∀ w : 𝕜, (env "g" + env "h"*w) * (env "d" + env "f"*w^2) = (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) * (env "a" + env "b"*w + env "c"*w^2) := fun w => by
    by_cases hh : env "h" = 0
    · have hg2 : env "c" * env "g" ^ 2 = 0 := by rw [hh] at h1; linear_combination h1
      have hg : env "g" = 0 := by simpa [hc0] using hg2
      rw [hh, hg]; ring
    · have hK : env "a" * env "c" * (env "a" * env "h" ^ 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero ha hc0) (mul_ne_zero ha (pow_ne_zero 2 hh))
      have hE : env "a" * env "c" * (env "a" * env "h" ^ 2) * ((env "g" + env "h"*w) * (env "d" + env "f"*w^2) - (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) * (env "a" + env "b"*w + env "c"*w^2)) = 0 := by
        linear_combination (env "a"*env "c"*env "d"*env "h"*w - env "c"^2*env "d"*env "g"*w^2) * h1 + (-env "a"*env "h"*w + w^2*(-env "b"*env "h" + env "c"*env "g")) * h2 + (-env "a"*env "c"*env "d"*env "g"*env "h"^2*(env "a" + env "b"*w + env "c"*w^2)) * hai + (-env "a"^2*env "f"*env "h"^3*w*(env "a" + env "b"*w + env "c"*w^2)) * hci
      exact sub_eq_zero.1 ((mul_eq_zero.1 hE).resolve_left hK)
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "m" + env "p") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body →
      (k < 0 → (env "g" + env "h"*w) ≠ 0) ∧ (q < 0 → (env "a" + env "b"*w + env "c"*w^2) ≠ 0) ∧ (k < 0 → (env "d" + env "f"*w^2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have hR : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body →
      (k < 0 → (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) ≠ 0) ∧ (k + q < 0 → (env "a" + env "b"*w + env "c"*w^2) ≠ 0) := by
    intro w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    refine ⟨fun hk hQ0 => mul_ne_zero (h1' hk) (h3' hk) (by rw [hQ w, hQ0, zero_mul]), fun hkq hA0 => ?_⟩
    by_cases hq : q < 0
    · exact h2' hq hA0
    · exact mul_ne_zero (h1' (by omega)) (h3' (by omega)) (by rw [hQ w, hA0, mul_zero])
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hr1, hr2⟩ := hR w hw
    simp [Defined, eval, hkm, hkmp, Toolkit.toInt_neg_one, Toolkit.toInt_two, ha, hc0]
    first | exact ⟨hr1, hr2⟩ | exact ⟨hr2, hr1⟩ | tauto
  · exact Eventually.of_forall fun w => by simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have hz : (env "a" + env "b"*t + env "c"*t^2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hA0 : (env "a" + env "b"*t + env "c"*t^2) = 0
      · have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.1 (by omega) hA0
        have hk : 0 ≤ k := by
          by_contra hk
          exact mul_ne_zero (ht.1 (by omega)) (ht.2.2 (by omega)) (by rw [hQ t, hA0, mul_zero])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hA0
    have e1 : (env "g" + env "h"*t) ^ k * (env "d" + env "f"*t^2) ^ k = (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * t * (env "c")⁻¹) ^ k * (env "a" + env "b"*t + env "c"*t^2) ^ k := by
      rw [← mul_zpow, ← mul_zpow, hQ t]
    have e2 : (env "a" + env "b"*t + env "c"*t^2) ^ (k + q) = (env "a" + env "b"*t + env "c"*t^2) ^ k * (env "a" + env "b"*t + env "c"*t^2) ^ q := zpow_add' hz
    simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, eval, hkm, hkp, hkmp, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    rw [e2]
    linear_combination (-(env "a" + env "b"*t + env "c"*t^2) ^ q) * e1

theorem rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.Holds .real :=
  rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.Holds .complex :=
  rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- **1.2.1.6 #8** with `a ≠ 0` and `c ≠ 0`: `(g + h x) (d + f x^2)` is `(d g/a + f h x/c) (a + c x^2)`. -/
theorem rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate.conditions rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate.body rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate.result rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate.integrals := by
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "a"*env "h"^2 + env "c"*env "g"^2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have h2 : env "a"^2*env "f"*env "h"^2 + env "c"^2*env "d"*env "g"^2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have hai : env "a" * (env "a")⁻¹ = 1 := mul_inv_cancel₀ ha
  have hci : env "c" * (env "c")⁻¹ = 1 := mul_inv_cancel₀ hc0
  have hQ : ∀ w : 𝕜, (env "g" + env "h"*w) * (env "d" + env "f"*w^2) = (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) * (env "a" + env "c"*w^2) := fun w => by
    by_cases hh : env "h" = 0
    · have hg2 : env "c" * env "g" ^ 2 = 0 := by rw [hh] at h1; linear_combination h1
      have hg : env "g" = 0 := by simpa [hc0] using hg2
      rw [hh, hg]; ring
    · have hK : env "a" * env "c" * (env "a" * env "h" ^ 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero ha hc0) (mul_ne_zero ha (pow_ne_zero 2 hh))
      have hE : env "a" * env "c" * (env "a" * env "h" ^ 2) * ((env "g" + env "h"*w) * (env "d" + env "f"*w^2) - (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) * (env "a" + env "c"*w^2)) = 0 := by
        linear_combination (env "a"*env "c"*env "d"*env "h"*w - env "c"^2*env "d"*env "g"*w^2) * h1 + (-env "a"*env "h"*w + env "c"*env "g"*w^2) * h2 + (-env "a"*env "c"*env "d"*env "g"*env "h"^2*(env "a" + env "c"*w^2)) * hai + (-env "a"^2*env "f"*env "h"^3*w*(env "a" + env "c"*w^2)) * hci
      exact sub_eq_zero.1 ((mul_eq_zero.1 hE).resolve_left hK)
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "m" + env "p") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate.body →
      (k < 0 → (env "g" + env "h"*w) ≠ 0) ∧ (q < 0 → (env "a" + env "c"*w^2) ≠ 0) ∧ (k < 0 → (env "d" + env "f"*w^2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have hR : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate.body →
      (k < 0 → (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) ≠ 0) ∧ (k + q < 0 → (env "a" + env "c"*w^2) ≠ 0) := by
    intro w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    refine ⟨fun hk hQ0 => mul_ne_zero (h1' hk) (h3' hk) (by rw [hQ w, hQ0, zero_mul]), fun hkq hA0 => ?_⟩
    by_cases hq : q < 0
    · exact h2' hq hA0
    · exact mul_ne_zero (h1' (by omega)) (h3' (by omega)) (by rw [hQ w, hA0, mul_zero])
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hr1, hr2⟩ := hR w hw
    simp [Defined, eval, hkm, hkmp, Toolkit.toInt_neg_one, Toolkit.toInt_two, ha, hc0]
    first | exact ⟨hr1, hr2⟩ | exact ⟨hr2, hr1⟩ | tauto
  · exact Eventually.of_forall fun w => by simp [rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have hz : (env "a" + env "c"*t^2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hA0 : (env "a" + env "c"*t^2) = 0
      · have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.1 (by omega) hA0
        have hk : 0 ≤ k := by
          by_contra hk
          exact mul_ne_zero (ht.1 (by omega)) (ht.2.2 (by omega)) (by rw [hQ t, hA0, mul_zero])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hA0
    have e1 : (env "g" + env "h"*t) ^ k * (env "d" + env "f"*t^2) ^ k = (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * t * (env "c")⁻¹) ^ k * (env "a" + env "c"*t^2) ^ k := by
      rw [← mul_zpow, ← mul_zpow, hQ t]
    have e2 : (env "a" + env "c"*t^2) ^ (k + q) = (env "a" + env "c"*t^2) ^ k * (env "a" + env "c"*t^2) ^ q := zpow_add' hz
    simp [rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate, eval, hkm, hkp, hkmp, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    rw [e2]
    linear_combination (-(env "a" + env "c"*t^2) ^ q) * e1

theorem rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate.Holds .real :=
  rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate.Holds .complex :=
  rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- **1.2.1.6 #10** with `e ≠ 0` and `f ≠ 0`: `x (a + c x²) = (a/e + c x/f) (e x + f x²)`. -/
theorem rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.body rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.result rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hc t hF
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "c" * env "e" ^ 2 + env "a" * env "f" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "e") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "f") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have hei : env "e" * (env "e")⁻¹ = 1 := mul_inv_cancel₀ he
  have hfi : env "f" * (env "f")⁻¹ = 1 := mul_inv_cancel₀ hf
  have hQ : ∀ w : 𝕜, w * (env "a" + env "c" * w ^ 2) = (env "a" * (env "e")⁻¹ + env "c" * (env "f")⁻¹ * w) * (env "e" * w + env "f" * w ^ 2) := fun w => by
    linear_combination (-w ^ 2 * (env "e")⁻¹ * (env "f")⁻¹) * h1 +
      (-env "a" * w + w ^ 2 * env "c" * env "e" * (env "f")⁻¹) * hei +
      (-env "c" * w ^ 3 + w ^ 2 * env "a" * env "f" * (env "e")⁻¹) * hfi
  rcases hkp : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkp, hkq] at h
  have hp : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq' : env "q" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkq
  have hkpq : I.toInt? (env "p" + env "q") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hp, hq']; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.body →
      (k < 0 → w ≠ 0) ∧ (k < 0 → (env "a" + env "c" * w ^ 2) ≠ 0) ∧ (q < 0 → (env "e" * w + env "f" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkp, hkq, Toolkit.toInt_two] at h
    tauto
  have hR : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.body →
      (k < 0 → (env "a" * (env "e")⁻¹ + env "c" * (env "f")⁻¹ * w) ≠ 0) ∧ (k + q < 0 → (env "e" * w + env "f" * w ^ 2) ≠ 0) := by
    intro w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    refine ⟨fun hk hQ0 => mul_ne_zero (h1' hk) (h2' hk) (by rw [hQ w, hQ0, zero_mul]), fun hkq hB0 => ?_⟩
    by_cases hq : q < 0
    · exact h3' hq hB0
    · exact mul_ne_zero (h1' (by omega)) (h2' (by omega)) (by rw [hQ w, hB0, mul_zero])
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hr1, hr2⟩ := hR w hw
    simp [Defined, eval, hkp, hkpq, Toolkit.toInt_neg_one, Toolkit.toInt_two, he, hf]
    first | exact ⟨hr1, hr2⟩ | exact ⟨hr2, hr1⟩ | tauto
  · exact Eventually.of_forall fun w => by simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have hz : (env "e" * t + env "f" * t ^ 2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hB0 : (env "e" * t + env "f" * t ^ 2) = 0
      · have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.2 (by omega) hB0
        have hk : 0 ≤ k := by
          by_contra hk
          exact mul_ne_zero (ht.1 (by omega)) (ht.2.1 (by omega)) (by rw [hQ t, hB0, mul_zero])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hB0
    have e1 : t ^ k * (env "a" + env "c" * t ^ 2) ^ k = (env "a" * (env "e")⁻¹ + env "c" * (env "f")⁻¹ * t) ^ k * (env "e" * t + env "f" * t ^ 2) ^ k := by
      rw [← mul_zpow, ← mul_zpow, hQ t]
    have e2 : (env "e" * t + env "f" * t ^ 2) ^ (k + q) = (env "e" * t + env "f" * t ^ 2) ^ k * (env "e" * t + env "f" * t ^ 2) ^ q := zpow_add' hz
    simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, eval, hkp, hkq, hkpq, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    rw [e2]
    linear_combination (-(env "e" * t + env "f" * t ^ 2) ^ q) * e1

theorem rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.Holds .real :=
  rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.Holds .complex :=
  rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.6 #9** with `e ≠ 0` and `f ≠ 0`: `x (a + b x + c x²) = (a/e + c x/f) (e x + f x²)`. -/
theorem rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate.conditions rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate.body rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate.result rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate.integrals := by
  intro env hc t hF
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "c" * env "e" ^ 2 - env "b" * env "e" * env "f" + env "a" * env "f" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "f"))) (.app2 .mul (.var "a") (.pow (.var "f") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have hei : env "e" * (env "e")⁻¹ = 1 := mul_inv_cancel₀ he
  have hfi : env "f" * (env "f")⁻¹ = 1 := mul_inv_cancel₀ hf
  have hQ : ∀ w : 𝕜, w * (env "a" + env "b" * w + env "c" * w ^ 2) = (env "a" * (env "e")⁻¹ + env "c" * (env "f")⁻¹ * w) * (env "e" * w + env "f" * w ^ 2) := fun w => by
    linear_combination (-w ^ 2 * (env "e")⁻¹ * (env "f")⁻¹) * h1 +
      (-env "a" * w + w ^ 2 * env "c" * env "e" * (env "f")⁻¹ - env "b" * w ^ 2) * hei +
      (-env "c" * w ^ 3 + w ^ 2 * env "a" * env "f" * (env "e")⁻¹ - env "b" * w ^ 2 * env "e" * (env "e")⁻¹) * hfi
  rcases hkp : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate, Defined, eval, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate, Defined, eval, hkp, hkq] at h
  have hp : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq' : env "q" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkq
  have hkpq : I.toInt? (env "p" + env "q") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hp, hq']; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate.body →
      (k < 0 → w ≠ 0) ∧ (k < 0 → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0) ∧ (q < 0 → (env "e" * w + env "f" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate, Defined, eval, hkp, hkq, Toolkit.toInt_two] at h
    tauto
  have hR : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate.body →
      (k < 0 → (env "a" * (env "e")⁻¹ + env "c" * (env "f")⁻¹ * w) ≠ 0) ∧ (k + q < 0 → (env "e" * w + env "f" * w ^ 2) ≠ 0) := by
    intro w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    refine ⟨fun hk hQ0 => mul_ne_zero (h1' hk) (h2' hk) (by rw [hQ w, hQ0, zero_mul]), fun hkq hB0 => ?_⟩
    by_cases hq : q < 0
    · exact h3' hq hB0
    · exact mul_ne_zero (h1' (by omega)) (h2' (by omega)) (by rw [hQ w, hB0, mul_zero])
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hr1, hr2⟩ := hR w hw
    simp [Defined, eval, hkp, hkpq, Toolkit.toInt_neg_one, Toolkit.toInt_two, he, hf]
    first | exact ⟨hr1, hr2⟩ | exact ⟨hr2, hr1⟩ | tauto
  · exact Eventually.of_forall fun w => by simp [rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have hz : (env "e" * t + env "f" * t ^ 2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hB0 : (env "e" * t + env "f" * t ^ 2) = 0
      · have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.2 (by omega) hB0
        have hk : 0 ≤ k := by
          by_contra hk
          exact mul_ne_zero (ht.1 (by omega)) (ht.2.1 (by omega)) (by rw [hQ t, hB0, mul_zero])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hB0
    have e1 : t ^ k * (env "a" + env "b" * t + env "c" * t ^ 2) ^ k = (env "a" * (env "e")⁻¹ + env "c" * (env "f")⁻¹ * t) ^ k * (env "e" * t + env "f" * t ^ 2) ^ k := by
      rw [← mul_zpow, ← mul_zpow, hQ t]
    have e2 : (env "e" * t + env "f" * t ^ 2) ^ (k + q) = (env "e" * t + env "f" * t ^ 2) ^ k * (env "e" * t + env "f" * t ^ 2) ^ q := zpow_add' hz
    simp [rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate, eval, hkp, hkq, hkpq, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    rw [e2]
    linear_combination (-(env "e" * t + env "f" * t ^ 2) ^ q) * e1

theorem rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate.Holds .real :=
  rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate.Holds .complex :=
  rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.6 #14: rewriting as the same integral. -/
theorem rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated.conditions
      rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated.body rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated.result
      rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated_holds_real : rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated_holds_complex : rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.6 #15: rewriting as the same integral. -/
theorem rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.conditions
      rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.body rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.result
      rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_real : rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_complex : rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.6 #16: raising `p` by 1 and lowering `q` by 1. -/
theorem rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction.conditions
      rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction.body rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction.result
      rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hl1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + e * v + f * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t + f * t ^ 2) (q + (-1)) = P.pow (d + e * t + f * t ^ 2) q /
    (d + e * t + f * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t + f * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W3 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction_holds_real : rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction_holds_complex : rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 1.2.1.6 #18: raising `p` by 1 and lowering `q` by 1. -/
theorem rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction.conditions
      rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction.body rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction.result
      rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env
    "h" = h, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + f * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + f * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + f * t ^ 2) (q + (-1)) = P.pow (d + f * t ^ 2) q / (d + f * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + f * t ^ 2) (q + (-1)) = W2 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W3 at *
  generalize P.pow (d + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction_holds_real : rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction_holds_complex : rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 1.2.1.6 #19: raising `p` by 1. -/
theorem rubi01_02_01_05Rule029TwoQuadraticPowersTimesLinearReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule029TwoQuadraticPowersTimesLinearReduction.conditions
      rubi01_02_01_05Rule029TwoQuadraticPowersTimesLinearReduction.body rubi01_02_01_05Rule029TwoQuadraticPowersTimesLinearReduction.result
      rubi01_02_01_05Rule029TwoQuadraticPowersTimesLinearReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule029TwoQuadraticPowersTimesLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn1, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + e * v + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t + f * t ^ 2) (q + 1) = P.pow (d + e * t + f * t ^ 2) q *
    (d + e * t + f * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t + f * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : (c * d + -(a * f)) ^ 2 + (a * e + -(b * d)) * (c * e + -(b * f)) = w3 at *
  generalize hw4 : p + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  grind

theorem rubi01_02_01_05Rule029TwoQuadraticPowersTimesLinearReduction_holds_real : rubi01_02_01_05Rule029TwoQuadraticPowersTimesLinearReduction.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule029TwoQuadraticPowersTimesLinearReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule029TwoQuadraticPowersTimesLinearReduction_holds_complex : rubi01_02_01_05Rule029TwoQuadraticPowersTimesLinearReduction.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule029TwoQuadraticPowersTimesLinearReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.2.1.6 #21: raising `p` by 1. -/
theorem rubi01_02_01_05Rule031QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule031QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction.conditions
      rubi01_02_01_05Rule031QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction.body rubi01_02_01_05Rule031QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction.result
      rubi01_02_01_05Rule031QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule031QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env
    "h" = h, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn2, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + f * t ^ 2) (q + 1) = P.pow (d + f * t ^ 2) q * (d + f * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + f * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : b ^ 2 * d * f + (c * d + -(a * f)) ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_05Rule031QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction_holds_real : rubi01_02_01_05Rule031QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule031QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule031QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction_holds_complex : rubi01_02_01_05Rule031QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule031QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.1.6 #20: raising `p` by 1. -/
theorem rubi01_02_01_05Rule030QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule030QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction.conditions
      rubi01_02_01_05Rule030QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction.body
        rubi01_02_01_05Rule030QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction.result
      rubi01_02_01_05Rule030QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule030QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "h" = h, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn4, hn3, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + e * v + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t + f * t ^ 2) (q + 1) = P.pow (d + e * t + f * t ^ 2) q *
    (d + e * t + f * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t + f * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W2 at *
  generalize P.pow (a + c * t ^ 2) (p + 1) = W3 at *
  generalize P.pow (a + c * t ^ 2) p = W4 at *
  generalize hz1 : a + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : e ^ 2 + -(4 * d * f) = w1 at *
  generalize hw2 : a * c * e ^ 2 + (c * d + -(a * f)) ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_05Rule030QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction_holds_real : rubi01_02_01_05Rule030QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction.HoldsForAllExponents .real
  :=
  rubi01_02_01_05Rule030QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule030QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction_holds_complex : rubi01_02_01_05Rule030QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction.HoldsForAllExponents
  .complex :=
  rubi01_02_01_05Rule030QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #5: for an integer `m`, the factor `(g + h x)^m` joins the two quadratic powers. -/
theorem rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.conditions
      rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.body
      rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.result rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, ⟨k, hk⟩, ha, hc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined (g + h * x) k) (h₂ : P.powDefined (d + e * x + f * x ^ 2) k)
      (h₃ : P.powDefined (a + b * x + c * x ^ 2) p) :=
    Toolkit.pow_mul_pow_transfer_between_factors K (n := d * g * a⁻¹ + f * h * x * c⁻¹) (by
      linear_combination Toolkit.linear_mul_quadratic_eq_scaled_product (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) ha hc
        (by linear_combination h1) (by linear_combination h2) (K.ne_zero _ _ h₁)) h₁ h₂ h₃
  have hS := (hL.and (hD.and hA)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl ha, Or.inl hc⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]
  ring

theorem rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_real : rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_complex : rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #6: for an integer `m`, the factor `(g + h x)^m` joins the two quadratic powers. -/
theorem rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.conditions
      rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.body
      rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.result rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, ⟨k, hk⟩, ha, hc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined (g + h * x) k) (h₂ : P.powDefined (d + e * x + f * x ^ 2) k)
      (h₃ : P.powDefined (a + c * x ^ 2) p) :=
    Toolkit.pow_mul_pow_transfer_between_factors K (n := d * g * a⁻¹ + f * h * x * c⁻¹) (by
      linear_combination Toolkit.linear_mul_quadratic_eq_scaled_product (a := a) (b := 0) (c := c) (d := d) (e := e) (f := f) ha hc
        (by linear_combination h1) (by linear_combination h2) (K.ne_zero _ _ h₁)) h₁ h₂ h₃
  have hS := (hL.and (hD.and hA)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl ha, Or.inl hc⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]
  ring

theorem rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_real : rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex : rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #7: for an integer `m`, the factor `(g + h x)^m` joins the two quadratic powers. -/
theorem rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.conditions
      rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body
      rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.result rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, ⟨k, hk⟩, ha, hc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined (g + h * x) k) (h₂ : P.powDefined (d + f * x ^ 2) k)
      (h₃ : P.powDefined (a + b * x + c * x ^ 2) p) :=
    Toolkit.pow_mul_pow_transfer_between_factors K (n := d * g * a⁻¹ + f * h * x * c⁻¹) (by
      linear_combination Toolkit.linear_mul_quadratic_eq_scaled_product (a := a) (b := b) (c := c) (d := d) (e := 0) (f := f) ha hc
        (by linear_combination h1) (by linear_combination h2) (K.ne_zero _ _ h₁)) h₁ h₂ h₃
  have hS := (hL.and (hD.and hA)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl ha, Or.inl hc⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]
  ring

theorem rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real : rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex : rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #8: for an integer `m`, the factor `(g + h x)^m` joins the two quadratic powers. -/
theorem rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate.conditions
      rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate.body
      rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate.result rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, ⟨k, hk⟩, ha, hc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined (g + h * x) k) (h₂ : P.powDefined (d + f * x ^ 2) k)
      (h₃ : P.powDefined (a + c * x ^ 2) p) :=
    Toolkit.pow_mul_pow_transfer_between_factors K (n := d * g * a⁻¹ + f * h * x * c⁻¹) (by
      linear_combination Toolkit.linear_mul_quadratic_eq_scaled_product (a := a) (b := 0) (c := c) (d := d) (e := 0) (f := f) ha hc
        (by linear_combination h1) (by linear_combination h2) (K.ne_zero _ _ h₁)) h₁ h₂ h₃
  have hS := (hL.and (hD.and hA)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl ha, Or.inl hc⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]
  ring

theorem rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate_holds_real : rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate_holds_complex : rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #10: for an integer `p`, the factor `x^p` joins the two quadratic powers. -/
theorem rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.conditions
      rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.body
      rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.result rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, ⟨k, hk⟩, he, hf⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined x k) (h₂ : P.powDefined (a + c * x ^ 2) k)
      (h₃ : P.powDefined (e * x + f * x ^ 2) q) :=
    Toolkit.pow_mul_pow_transfer_between_factors K (n := a * e⁻¹ + c * f⁻¹ * x) (by
      field_simp
      linear_combination -x ^ 2 * h1) h₁ h₂ h₃
  have hS := (hL.and (hA.and hD)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl he, Or.inl hf⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]

theorem rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_real : rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex : rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #9: for an integer `p`, the factor `x^p` joins the two quadratic powers. -/
theorem rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate.conditions
      rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate.body
      rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate.result rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h1, ⟨k, hk⟩, he, hf⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined x k) (h₂ : P.powDefined (a + b * x + c * x ^ 2) k)
      (h₃ : P.powDefined (e * x + f * x ^ 2) q) :=
    Toolkit.pow_mul_pow_transfer_between_factors K (n := a * e⁻¹ + c * f⁻¹ * x) (by
      field_simp
      linear_combination -x ^ 2 * h1) h₁ h₂ h₃
  have hS := (hL.and (hA.and hD)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl he, Or.inl hf⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]

theorem rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_real : rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_complex : rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #17: raising the exponent of `a + c x^2` and lowering that of `d + e x + f x^2`. -/
theorem rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.conditions
      rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.body
      rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.result rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨ha, hc⟩, hp⟩ := hcs
  obtain ⟨hA, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_one hx
  have hDi := hD.mono fun x hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have dl : HasDerivAt (fun v => a * h + -(g * c * v)) (-(g * c)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (g * c)).neg.const_add (a * h)
  convert (((dl.mul (Toolkit.hasDerivAt_pow_even_quadratic K hAi.self_of_nhds)).mul
    (Toolkit.hasDerivAt_pow_quadratic K hD.self_of_nhds)).const_mul (2 * a * c * (p + 1))⁻¹).add
    (h1.const_mul (2 * (4 * a * c * (p + 1))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_neg_one q hD0]
  generalize P.pow (a + c * t ^ 2) p = U, P.pow (d + e * t + f * t ^ 2) q = W
  generalize hzA : a + c * t ^ 2 = Az at hA0 ⊢
  generalize hzD : d + e * t + f * t ^ 2 = Dz at hD0 ⊢
  field_simp
  rw [← hzA, ← hzD]
  ring

theorem rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_real : rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_complex : rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #22: lowering the exponent of `a + b x + c x^2` and raising that of `d + e x + f x^2`. -/
theorem rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.conditions
      rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body
      rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.result rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, hf, hpq⟩ := hcs
  obtain ⟨hA, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  convert (((Toolkit.hasDerivAt_pow_quadratic K hA.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_quadratic K hDi.self_of_nhds)).const_mul (h * (2 * f * (p + q + 1))⁻¹)).add
    (h1.const_mul (-(2 * f * (p + q + 1))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_neg_one p hA0, K.pow_add_one q hD0]
  generalize P.pow (a + b * t + c * t ^ 2) p = U, P.pow (d + e * t + f * t ^ 2) q = W
  generalize hzA : a + b * t + c * t ^ 2 = Az at hA0 ⊢
  generalize hzD : d + e * t + f * t ^ 2 = Dz at hD0 ⊢
  field_simp
  rw [← hzA, ← hzD]
  ring

theorem rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_real : rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_complex : rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #23: lowering the exponent of `a + c x^2` and raising that of `d + e x + f x^2`. -/
theorem rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.conditions
      rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.body
      rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.result rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, hf, hpq⟩ := hcs
  obtain ⟨hA, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  convert (((Toolkit.hasDerivAt_pow_even_quadratic K hA.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_quadratic K hDi.self_of_nhds)).const_mul (h * (2 * f * (p + q + 1))⁻¹)).add
    (h1.const_mul ((2 * f * (p + q + 1))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_neg_one p hA0, K.pow_add_one q hD0]
  generalize P.pow (a + c * t ^ 2) p = U, P.pow (d + e * t + f * t ^ 2) q = W
  generalize hzA : a + c * t ^ 2 = Az at hA0 ⊢
  generalize hzD : d + e * t + f * t ^ 2 = Dz at hD0 ⊢
  field_simp
  rw [← hzA, ← hzD]
  ring

theorem rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_real : rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_complex : rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Release #3 with its nondegeneracy condition: at `a = d = g = 1`, all other constants `0`, the
integrand is `1`, but the integral contains a power of `0`. -/
theorem rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_not_holds_real :
    ¬rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" ∨ s = "d" ∨ s = "g" then 1 else 0
  have hcs : ∀ c ∈ rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate, rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      PowerExtension.real, FieldInterpretation.real, env]
    exact ⟨⟨2, Toolkit.intValue_two_of_field, by norm_num⟩, 0, (intValue?_eq_some_iff _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.body := by
    simp [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate, rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting, DefinedWithPowers, evalWithPowers,
      PowerExtension.real, FieldInterpretation.real, Function.update, env]
    filter_upwards with v using Or.inl ⟨2, Toolkit.intValue_two_of_field, by norm_num⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate, rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting, DefinedWithPowers, evalWithPowers,
      PowerExtension.real, FieldInterpretation.real, Function.update, env] at hI

/-- The same constants over `ℂ`. -/
theorem rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_not_holds_complex :
    ¬rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" ∨ s = "d" ∨ s = "g" then 1 else 0
  have hcs : ∀ c ∈ rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate, rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      PowerExtension.complex, FieldInterpretation.complex, env]
    exact ⟨⟨2, Toolkit.intValue_two_of_field, by norm_num⟩, 0, (intValue?_eq_some_iff _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.body := by
    simp [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate, rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting, DefinedWithPowers, evalWithPowers,
      PowerExtension.complex, FieldInterpretation.complex, Function.update, env]
    filter_upwards with v using Or.inl ⟨2, Toolkit.intValue_two_of_field, by norm_num⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate, rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting, DefinedWithPowers, evalWithPowers,
      PowerExtension.complex, FieldInterpretation.complex, Function.update, env] at hI

/-- Release #4 with its nondegeneracy condition: at `a = d = g = 1`, all other constants `0`, the
integrand is `1`, but the integral contains a power of `0`. -/
theorem rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_not_holds_real :
    ¬rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" ∨ s = "d" ∨ s = "g" then 1 else 0
  have hcs : ∀ c ∈ rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      PowerExtension.real, FieldInterpretation.real, env]
    exact ⟨⟨2, Toolkit.intValue_two_of_field, by norm_num⟩, 0, (intValue?_eq_some_iff _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body := by
    simp [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, DefinedWithPowers, evalWithPowers,
      PowerExtension.real, FieldInterpretation.real, Function.update, env]
    filter_upwards with v using Or.inl ⟨2, Toolkit.intValue_two_of_field, by norm_num⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, DefinedWithPowers, evalWithPowers,
      PowerExtension.real, FieldInterpretation.real, Function.update, env] at hI

/-- The same constants over `ℂ`. -/
theorem rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_not_holds_complex :
    ¬rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" ∨ s = "d" ∨ s = "g" then 1 else 0
  have hcs : ∀ c ∈ rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      PowerExtension.complex, FieldInterpretation.complex, env]
    exact ⟨⟨2, Toolkit.intValue_two_of_field, by norm_num⟩, 0, (intValue?_eq_some_iff _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body := by
    simp [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, DefinedWithPowers, evalWithPowers,
      PowerExtension.complex, FieldInterpretation.complex, Function.update, env]
    filter_upwards with v using Or.inl ⟨2, Toolkit.intValue_two_of_field, by norm_num⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, DefinedWithPowers, evalWithPowers,
      PowerExtension.complex, FieldInterpretation.complex, Function.update, env] at hI

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting_holds_complex_integer_exponents : rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting, rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting_holds_real_integer_exponents : rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting, rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting, rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting, rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting, rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting_holds_real_integer_exponents : rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting, rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction_holds_complex_integer_exponents : rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction, rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction_holds_complex : rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction, rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction_holds_real : rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction, rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction_holds_real_integer_exponents : rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction, rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06_holds_complex_integer_exponents : rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06, rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h4 := h (.ne (.var "q") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06_holds_complex : rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06, rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h4 := h (.ne (.var "q") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06_holds_real : rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06, rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h4 := h (.ne (.var "q") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06_holds_real_integer_exponents : rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06, rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h4 := h (.ne (.var "q") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction_holds_complex_integer_exponents : rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction, rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h4 := h (.ne (.var "q") (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction_holds_complex : rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction, rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h4 := h (.ne (.var "q") (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction_holds_real : rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction, rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h4 := h (.ne (.var "q") (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction_holds_real_integer_exponents : rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction, rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      have h4 := h (.ne (.var "q") (.int 0)) (by simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewriting_holds_complex_integer_exponents : rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewriting, rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewriting_holds_complex : rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewriting, rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewriting_holds_real : rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewriting, rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewriting_holds_real_integer_exponents : rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewriting, rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting, rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting, rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting, rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting_holds_real_integer_exponents : rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting, rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewriting, rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewriting_holds_complex : rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewriting, rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewriting_holds_real : rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewriting, rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewriting_holds_real_integer_exponents : rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewriting, rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewriting_holds_complex_integer_exponents : rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewriting, rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewriting_holds_complex : rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewriting, rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewriting_holds_real : rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewriting, rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewriting_holds_real_integer_exponents : rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewriting, rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_05Rule001LinearPowerTimesTwoQuadraticPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule001LinearPowerTimesTwoQuadraticPowersRewriting.conditions rubi01_02_01_05Rule001LinearPowerTimesTwoQuadraticPowersRewriting.body rubi01_02_01_05Rule001LinearPowerTimesTwoQuadraticPowersRewriting.result rubi01_02_01_05Rule001LinearPowerTimesTwoQuadraticPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_05Rule001LinearPowerTimesTwoQuadraticPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "g" = g, env "h" = h₀, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p, env "d" = d, env "e" = e, env "f" = f, env "q" = q at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : c = a * f / d := (eq_div_iff (H7)).2 (by linear_combination hq1)
  obtain rfl : b = a * e / d := (eq_div_iff (H7)).2 (by linear_combination hq2)
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (a * f / d * f⁻¹)) := by
    rcases Ho1 with h | ⟨-, hHo1⟩
    · exact Or.inl h
    refine Or.inr ?_
    · rw [show a * f / d * f⁻¹ = (a * f / d * f⁻¹) by (field_simp)]
      exact hHo1
  have hs_1 : a + a * e / d * x + a * f / d * x ^ 2 = (a * f / d * f⁻¹) * ((d + e * x + f
      * x ^ 2)) := by field_simp
  have hk1 := L.scale (a * f / d * f⁻¹) ((d + e * x + f * x ^ 2)) p hc_1 (by rw [← hs_1]; exact H12)
  have hp1 : P.powDefined (a + a * e / d * x + a * f / d * x ^ 2) p ∧ P.pow (a + a * e / d
      * x + a * f / d * x ^ 2) p = P.pow (a * f / d * f⁻¹) p * P.pow (d + e * x + f * x ^ 2) p :=
      ⟨H12, by rw [hs_1, hk1.2.2]⟩
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := d + e * x + f * x ^ 2) (e := p + q) (r := P.pow (d + e * x + f
      * x ^ 2) p * P.pow (d + e * x + f * x ^ 2) q) 1 1 0 hk1.2.1 H13
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H11, hp2.1⟩, ⟨H9, hk1.1⟩, ?_⟩
  ring

theorem rubi01_02_01_05Rule001LinearPowerTimesTwoQuadraticPowersRewriting_holds_real : rubi01_02_01_05Rule001LinearPowerTimesTwoQuadraticPowersRewriting.HoldsForAllExponents .real := rubi01_02_01_05Rule001LinearPowerTimesTwoQuadraticPowersRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_01_05Rule001LinearPowerTimesTwoQuadraticPowersRewriting_holds_complex : rubi01_02_01_05Rule001LinearPowerTimesTwoQuadraticPowersRewriting.HoldsForAllExponents .complex := rubi01_02_01_05Rule001LinearPowerTimesTwoQuadraticPowersRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi

