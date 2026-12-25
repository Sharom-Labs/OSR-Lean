module

public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
public import OSR.Toolkit.General
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MiscellaneousAlgebraic
import Mathlib.Data.String.Basic
import OSR.Toolkit.Algebraic
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate : CalculusRule := {rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting with
  id := rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.id ++ "Nondegenerate", conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0))] ++ [.ne (.var "d") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.conditions rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.body (.var "u") _root_.OSR.Toolkit.powerPOfBTimesEOverD := by
  intro env gs z w source
  have im : I.toInt? (-1:K) = some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have rel := gs rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  have hd := gs rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate,rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Condition.Holds,Defined,eval] at rel hd
  rcases hn : I.toInt? (env "n") with _|jn
  · project [assignmentWithUAndX,rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate,rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Defined,eval,hn,im] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [assignmentWithUAndX,rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate,rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Defined,eval,hp,hn,im] at source
  project [assignmentWithUAndX,rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate,rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,_root_.OSR.Toolkit.powerPOfBTimesEOverD,Defined,eval,hn,hp,im] at source ⊢
  have den : env "c"+env "d"*z^jn≠0 := by grind
  have ratio : env "e"*(env "a"+env "b"*z^jn)*(env "c"+env "d"*z^jn)⁻¹ =
      env "b"*env "e"*(env "d")⁻¹ := by
    exact linear_div_linear_eq_const_of_proportional rel hd den
  have nz : jp<0 → env "b"*env "e"*(env "d")⁻¹≠0 := by
    intro neg
    rw [← ratio]
    exact mul_ne_zero (mul_ne_zero (by grind) (by grind)) (inv_ne_zero den)
  rw [ratio]
  simp_all [mul_comm]

theorem rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_real_integer_exponents : rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.Holds .real :=
  scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.powerPOfBTimesEOverD) (by decide) (rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_complex_integer_exponents : rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.Holds .complex :=
  scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.powerPOfBTimesEOverD) (by decide) (rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.conditions rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.body rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.integrals[0].2 (.int 1) := by
  intro env _ z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  rcases hn : I.toInt? (env "n") with _|jn
  · project [assignmentWithUAndX,rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Defined,eval,hn,im] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [assignmentWithUAndX,rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Defined,eval,hp,hn,im] at source
  project [assignmentWithUAndX,rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Defined,eval,hn,hp,im] at source ⊢
  have den : env "c"+env "d"*z^jn≠0 := by grind
  have expand : env "e"*(env "a"+env "b"*z^jn) =
      env "a"*env "e"+env "b"*env "e"*z^jn := by ring
  have num : jp<0 → env "a"*env "e"+env "b"*env "e"*z^jn≠0 := by
    intro neg
    rw [←expand]
    exact mul_ne_zero (by grind) (by grind)
  have dn := zpow_ne_zero jp den
  rw [expand,mul_zpow,inv_zpow]
  grind

theorem rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_holds_real_integer_exponents : rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_weightedRecurrenceStep _)

theorem rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_holds_complex_integer_exponents : rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_weightedRecurrenceStep _)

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
open OSR OSR.Calculus

def rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate : CalculusRule := {rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting with
  id := rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting.id ++ "Nondegenerate", conditions := [.int (.var "q"), .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0))] ++ [.ne (.var "b") (.int 0)]}

def rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate : CalculusRule := {rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting with
  id := rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting.id ++ "Nondegenerate", conditions := [.int (.var "q"), .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))] ++ [.ne (.var "b") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.conditions rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.body rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at half
  have rel := gs rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at rel
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn] at source
  rcases hnon2 : I.toInt? (env "non2") with _|jnon2
  · project [rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn,hnon2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have vh := (I.toInt?_eq _ _).1 hnon2
  have de : jn=2*jnon2 := by
    exact_mod_cast (show (jn:K)=2*(jnon2:K) by rw [←vn,←vh,half];ring)
  project [rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn,hnon2] at source ⊢
  have factor : (env "a1"+env "b1"*z^jnon2)*(env "a2"+env "b2"*z^jnon2)=env "a1"*env "a2"+env "b1"*env "b2"*z^jn := by
    rw [de,zpow_two_mul_eq_sq]
    exact mul_linear_conjugates_of_cross_sum_zero _ _ _ _ _ rel
  have power := mul_zpow (env "a1"+env "b1"*z^jnon2) (env "a2"+env "b2"*z^jnon2) jp
  rw [factor] at power
  have nonzero : jp<0 → env "a1"*env "a2"+env "b1"*env "b2"*z^jn≠0 := by
    intro neg
    rw [←factor]
    exact mul_ne_zero (by grind) (by grind)
  grind

theorem rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_holds_real_integer_exponents : rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_weightedRecurrenceStep _)

theorem rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_weightedRecurrenceStep _)

theorem rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.body rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at half
  have rel := gs rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at rel
  have doubled := gs rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at doubled
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn] at source
  rcases hnon2 : I.toInt? (env "non2") with _|jnon2
  · project [rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn,hnon2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have dn2 : I.toInt? (env "n2")=some (2*jn) := by rwa [doubled]
  have vh := (I.toInt?_eq _ _).1 hnon2
  have de : jn=2*jnon2 := by
    exact_mod_cast (show (jn:K)=2*(jnon2:K) by rw [←vn,←vh,half];ring)
  project [rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn,hnon2,dbln,dn2] at source ⊢
  have factor : (env "a1"+env "b1"*z^jnon2)*(env "a2"+env "b2"*z^jnon2)=env "a1"*env "a2"+env "b1"*env "b2"*z^jn := by
    rw [de,zpow_two_mul_eq_sq]
    exact mul_linear_conjugates_of_cross_sum_zero _ _ _ _ _ rel
  have power := mul_zpow (env "a1"+env "b1"*z^jnon2) (env "a2"+env "b2"*z^jnon2) jp
  rw [factor] at power
  have nonzero : jp<0 → env "a1"*env "a2"+env "b1"*env "b2"*z^jn≠0 := by
    intro neg
    rw [←factor]
    exact mul_ne_zero (by grind) (by grind)
  grind

theorem rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

theorem rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

theorem rubi01_04_01Rule046FourBinomialPowersRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule046FourBinomialPowersRewriting.conditions rubi01_04_01Rule046FourBinomialPowersRewriting.body rubi01_04_01Rule046FourBinomialPowersRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs rubi01_04_01Rule046FourBinomialPowersRewriting.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule046FourBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at half
  have rel := gs rubi01_04_01Rule046FourBinomialPowersRewriting.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule046FourBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at rel
  rcases hr : I.toInt? (env "r") with _|jr
  · project [rubi01_04_01Rule046FourBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hr] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_04_01Rule046FourBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hr,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rubi01_04_01Rule046FourBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hr,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_04_01Rule046FourBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hr,hp,hq,hn] at source
  rcases hn2 : I.toInt? (env "n2") with _|jn2
  · project [rubi01_04_01Rule046FourBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hr,hp,hq,hn,hn2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have vh := (I.toInt?_eq _ _).1 hn2
  have de : jn=2*jn2 := by
    exact_mod_cast (show (jn:K)=2*(jn2:K) by rw [←vn,←vh,half];ring)
  project [rubi01_04_01Rule046FourBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hr,hp,hq,hn,hn2] at source ⊢
  have factor : (env "e1"+env "f1"*z^jn2)*(env "e2"+env "f2"*z^jn2)=env "e1"*env "e2"+env "f1"*env "f2"*z^jn := by
    rw [de,zpow_two_mul_eq_sq]
    exact mul_linear_conjugates_of_cross_sum_zero _ _ _ _ _ rel
  have power := mul_zpow (env "e1"+env "f1"*z^jn2) (env "e2"+env "f2"*z^jn2) jr
  rw [factor] at power
  have nonzero : jr<0 → env "e1"*env "e2"+env "f1"*env "f2"*z^jn≠0 := by
    intro neg
    rw [←factor]
    exact mul_ne_zero (by grind) (by grind)
  grind

theorem rubi01_04_01Rule046FourBinomialPowersRewriting_holds_real_integer_exponents : rubi01_04_01Rule046FourBinomialPowersRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule046FourBinomialPowersRewriting_weightedRecurrenceStep _)

theorem rubi01_04_01Rule046FourBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_04_01Rule046FourBinomialPowersRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule046FourBinomialPowersRewriting_weightedRecurrenceStep _)

theorem rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.conditions rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.body rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at rel
  have guard := gs rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at guard
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn] at source
  have vq := (I.toInt?_eq _ _).1 hq
  have dblq : I.toInt? (2*env "q")=some (2*jq) := (I.toInt?_eq _ _).2 (by rw [vq];push_cast;ring)
  project [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn,dblq] at source ⊢
  have dep := linear_eq_ratio_mul_linear (env "a") (env "b") (env "c") (env "d") (z^jn) guard rel
  have poweq := congrArg (fun y : K => y^jq) dep
  simp only [mul_zpow] at poweq
  have tw := zpow_two_mul_eq_sq (env "a"+env "b"*z^jn) jq
  have den : jq<0 → env "d"≠0 := by
    intro neg zero
    rw [zero,zero_mul,zero_mul] at dep
    grind
  have num : jq<0 → env "a"+env "b"*z^jn≠0 := by grind
  have shifted : 2*jq<0 → env "a"+env "b"*z^jn≠0 := fun h => num (by omega)
  have eqn : env "e"*(env "a"+env "b"*z^jn)^jq*(env "c"+env "d"*z^jn)^jq =
      env "e"*(env "d"*(env "b")⁻¹)^jq*(env "a"+env "b"*z^jn)^(2*jq) := by
    rw [tw,dep,mul_zpow]
    ring
  grind

theorem rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.conditions rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.body rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at rel
  have guard := gs rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at guard
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  project [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn,dbln] at source ⊢
  have fact := linear_mul_linear_of_cross_sum_zero (env "a") (env "b") (env "c") (env "d") (z^jn) guard rel
  rw [←zpow_two_mul_eq_sq] at fact
  have powers := mul_zpow (env "a"+env "b"*z^jn) (env "c"+env "d"*z^jn) jq
  rw [fact] at powers
  have nz : jq<0 → -(env "a")^2*env "d"*(env "b")⁻¹ + env "b"*env "d"*z^(2*jn)≠0 := by
    intro neg
    rw [←fact]
    exact mul_ne_zero (by grind) (by grind)
  have eqn : env "e"*(env "a"+env "b"*z^jn)^jq*(env "c"+env "d"*z^jn)^jq =
      env "e"*(-(env "a")^2*env "d"*(env "b")⁻¹ + env "b"*env "d"*z^(2*jn))^jq := by rw [powers];ring
  grind

theorem rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.conditions rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.body rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  clear gs
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  project [rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hn,dbln] at source ⊢
  have fact := const_mul_linear_mul_linear_eq_quadratic (env "a") (env "b") (env "c") (env "d") (env "e") (z^jn)
  rw [←zpow_two_mul_eq_sq] at fact
  rw [←fact]
  grind

theorem rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_holds_real_integer_exponents : rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_weightedRecurrenceStep _)

theorem rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_holds_complex_integer_exponents : rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_weightedRecurrenceStep _)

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
open OSR OSR.Calculus

def rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate : CalculusRule := {rubi01_04_01Rule034TwoFunctionPowersRewriting with
  id := rubi01_04_01Rule034TwoFunctionPowersRewriting.id ++ "Nondegenerate", conditions := [.int (.var "m")] ++ [.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 0))]}

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.conditions rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.body rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.integrals[0].2 _root_.OSR.Toolkit.reciprocalOfBPowerM := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i1 : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have guard := gs rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate,rubi01_04_01Rule034TwoFunctionPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,_root_.OSR.Toolkit.reciprocalOfBPowerM,Condition.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate,rubi01_04_01Rule034TwoFunctionPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,_root_.OSR.Toolkit.reciprocalOfBPowerM,hm] at source
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate,rubi01_04_01Rule034TwoFunctionPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,_root_.OSR.Toolkit.reciprocalOfBPowerM,hm,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have summn : I.toInt? ((env "m")+(env "n"))=some (jm+jn) := (I.toInt?_eq _ _).2 (by rw [vm,vn];push_cast;ring)
  project [rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate,rubi01_04_01Rule034TwoFunctionPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,_root_.OSR.Toolkit.reciprocalOfBPowerM,hm,hn,summn] at source ⊢
  have branch : env "b"≠0 ∨ jm=0 := by
    rcases guard with h|h
    · exact Or.inl h
    · right
      exact_mod_cast (show (jm:K)=0 by rw [←vm,h])
  obtain ⟨neg,nz,shift,val⟩ := zpow_mul_zpow_mul_eq_combined_zpow (env "b") (env "v") jm jn branch (by grind) (by intro h; exact mul_ne_zero (by grind) (by grind))
  grind

theorem rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfBPowerM) (by decide) (rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.Holds .complex := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfBPowerM) (by decide) (rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_weightedRecurrenceStep _)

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting _root_.OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting _root_.OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting
  _root_.OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting _root_.OSR.Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting _root_.OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #34: an integer power of `v` joins a power of `b v`. -/
theorem rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.conditions rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.body
      rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.result rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "m" = m, env "n" = n, env "v" = v, env "Fx" = Fx at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨-, hB⟩ := hF
  have hB0 := K.ne_zero _ _ hB
  have hb := left_ne_zero_of_mul hB0
  simp only [K.pow_int]
  refine ⟨K.defined_of_eq_add_int k hB (add_comm _ _), fun Φ h1 =>
    ⟨⟨K.int_defined b k hb, Or.inl (zpow_ne_zero k hb)⟩, ?_⟩⟩
  convert h1.const_mul (b ^ k)⁻¹ using 1
  rw [K.pow_eq_pow_mul_zpow k hB0 (add_comm _ _), mul_zpow]
  field_simp [zpow_ne_zero k hb]

theorem rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_real : rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_complex : rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #42: `(a1 + b1 x^(n/2))^p (a2 + b2 x^(n/2))^p = (a1 a2 + b1 b2 x^n)^p` when `a2 b1 + a1 b2 =
  0`. -/
theorem rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.conditions rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.body
      rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.result rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "q" = q, env "u" = u, env
    "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "non2" = non2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hh, hrel, h1, h2⟩ := hcs
  obtain ⟨⟨⟨hH, hA⟩, -, hB⟩, hN, hC⟩ := hF
  have h2n : 2 * non2 = n := by rw [hh]; field_simp
  have hs (x : 𝕜) (hx : P.powDefined x non2) : a1 * a2 + b1 * b2 * P.pow x n =
      (a1 + b1 * P.pow x non2) * (a2 + b2 * P.pow x non2) := by
    rw [← h2n, (Toolkit.pow_two_mul_eq_sq combine hx).2]
    linear_combination -P.pow x non2 * hrel
  have hp (x : 𝕜) := product a1 a2 b1 b2 (P.pow x non2) p h1 h2 hrel
  have hQ : ∀ᶠ x in 𝓝 t, P.powDefined (a1 * a2 + b1 * b2 * P.pow x n) p :=
    (hH.and (hA.and hB)).mono fun x h => (hs x h.1).symm ▸ (hp x h.2.1 h.2.2).1
  refine ⟨by tauto, fun Φ h3 => ?_⟩
  convert h3 using 1
  rw [hs t hH.self_of_nhds, (hp t hA.self_of_nhds hB.self_of_nhds).2]
  ring

theorem rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_holds_real : rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.HoldsForAllExponents .real :=
  rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast Toolkit.real_mul_pow_of_opposite_linears

theorem rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_holds_complex : rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.HoldsForAllExponents .complex :=
  rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast Toolkit.complex_mul_pow_of_opposite_linears

/-- #43: #42 next to a power of a trinomial. -/
theorem rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.body
      rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.result rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env "q" = q, env
    "u" = u, env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "non2" = non2, env
    "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hh, rfl, hrel, h1, h2⟩ := hcs
  obtain ⟨⟨⟨hH, hA⟩, -, hB⟩, ⟨hN, hN2⟩, hC⟩ := hF
  have h2n : 2 * non2 = n := by rw [hh]; field_simp
  have hs (x : 𝕜) (hx : P.powDefined x non2) : a1 * a2 + b1 * b2 * P.pow x n =
      (a1 + b1 * P.pow x non2) * (a2 + b2 * P.pow x non2) := by
    rw [← h2n, (Toolkit.pow_two_mul_eq_sq combine hx).2]
    linear_combination -P.pow x non2 * hrel
  have hp (x : 𝕜) := product a1 a2 b1 b2 (P.pow x non2) p h1 h2 hrel
  have hQ : ∀ᶠ x in 𝓝 t, P.powDefined (a1 * a2 + b1 * b2 * P.pow x n) p :=
    (hH.and (hA.and hB)).mono fun x h => (hs x h.1).symm ▸ (hp x h.2.1 h.2.2).1
  refine ⟨by tauto, fun Φ h3 => ?_⟩
  convert h3 using 1
  rw [hs t hH.self_of_nhds, (hp t hA.self_of_nhds hB.self_of_nhds).2]
  ring

theorem rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_real : rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast Toolkit.real_mul_pow_of_opposite_linears

theorem rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex : rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.HoldsForAllExponents .complex :=
  rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast Toolkit.complex_mul_pow_of_opposite_linears

/-- #46: #42 next to two powers of binomials. -/
theorem rubi01_04_01Rule046FourBinomialPowersRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule046FourBinomialPowersRewriting.conditions rubi01_04_01Rule046FourBinomialPowersRewriting.body
      rubi01_04_01Rule046FourBinomialPowersRewriting.result rubi01_04_01Rule046FourBinomialPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_04_01Rule046FourBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q, env "r" = r, env "e1" = e1, env "f1" = f1, env "e2" = e2, env "f2" = f2, env "n2" = n2
    at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hh, hrel, h1, h2⟩ := hcs
  obtain ⟨⟨⟨⟨hN, hP⟩, -, hC⟩, hH, hA⟩, -, hB⟩ := hF
  have h2n : 2 * n2 = n := by rw [hh]; field_simp
  have hs (x : 𝕜) (hx : P.powDefined x n2) : e1 * e2 + f1 * f2 * P.pow x n =
      (e1 + f1 * P.pow x n2) * (e2 + f2 * P.pow x n2) := by
    rw [← h2n, (Toolkit.pow_two_mul_eq_sq combine hx).2]
    linear_combination -P.pow x n2 * hrel
  have hp (x : 𝕜) := product e1 e2 f1 f2 (P.pow x n2) r h1 h2 hrel
  have hQ : ∀ᶠ x in 𝓝 t, P.powDefined (e1 * e2 + f1 * f2 * P.pow x n) r :=
    (hH.and (hA.and hB)).mono fun x h => (hs x h.1).symm ▸ (hp x h.2.1 h.2.2).1
  refine ⟨by tauto, fun Φ h3 => ?_⟩
  convert h3 using 1
  rw [hs t hH.self_of_nhds, (hp t hA.self_of_nhds hB.self_of_nhds).2]
  ring

theorem rubi01_04_01Rule046FourBinomialPowersRewriting_holds_real : rubi01_04_01Rule046FourBinomialPowersRewriting.HoldsForAllExponents .real :=
  rubi01_04_01Rule046FourBinomialPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast Toolkit.real_mul_pow_of_opposite_linears

theorem rubi01_04_01Rule046FourBinomialPowersRewriting_holds_complex : rubi01_04_01Rule046FourBinomialPowersRewriting.HoldsForAllExponents .complex :=
  rubi01_04_01Rule046FourBinomialPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast Toolkit.complex_mul_pow_of_opposite_linears

omit [CharZero 𝕜] in
/-- #52: `c + d x^n = (d / b) (a + b x^n)` when `b c = a d`, inside a power. -/
theorem rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.conditions rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.body
      rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.result rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "u" = u at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, hrel, hb⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have e2 (x : 𝕜) : P.pow x (2 * (k : 𝕜)) = x ^ (2 * k) := by exact_mod_cast K.pow_int x (2 * k)
  simp only [K.pow_int, e2] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, hE⟩ := hF
  have hC1 (y : 𝕜) : c + d * y = d * b⁻¹ * (a + b * y) := by
    field_simp
    linear_combination hrel
  have hd := left_ne_zero_of_mul (hC1 _ ▸ K.ne_zero _ _ hC.self_of_nhds)
  have hs (y : 𝕜) : e * (d * b⁻¹) ^ k * (a + b * y) ^ (2 * k) =
      e * (a + b * y) ^ k * (c + d * y) ^ k := by
    rw [hC1, mul_zpow _ (a + b * y), two_mul, zpow_add' (by
      by_cases h : k = 0
      · simp [h]
      · exact Or.inr (by omega))]
    ring
  have hA2 := hA.mono fun x h => K.int_defined _ (2 * k) (K.ne_zero _ _ h)
  push_cast at hA2
  simp only [hs]
  exact ⟨⟨⟨⟨Or.inl hb, K.int_defined _ k hd⟩, hN, hA2⟩, hE⟩, fun Φ h1 => h1⟩

theorem rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_real : rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_complex : rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #53: `(a + b x^n) (c + d x^n) = -a^2 d / b + b d x^(2 n)` when `b c = -a d`, inside a power. -/
theorem rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.conditions rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.body
      rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.result rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "u" = u at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, hrel, hb⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_int] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, hE⟩ := hF
  have hs (x : 𝕜) (hx : P.powDefined x n) : -(a ^ 2 * d * b⁻¹) + b * d * P.pow x (2 * n) =
      (a + b * P.pow x n) * (c + d * P.pow x n) := by
    rw [(Toolkit.pow_two_mul_eq_sq combine hx).2]
    field_simp
    linear_combination (-a - b * P.pow x n) * hrel
  have hD := (hN.and (hA.and hC)).mono fun x h => (hs x h.1).symm ▸ K.int_defined _ k
    (mul_ne_zero (K.ne_zero _ _ h.2.1) (K.ne_zero _ _ h.2.2))
  have hG := (hN.and hE).mono fun x h => show P.powDefined
      (e * (-(a ^ 2 * d * b⁻¹) + b * d * P.pow x (2 * n)) ^ k) p by
    rw [hs x h.1, mul_zpow, ← mul_assoc]
    exact h.2
  refine ⟨⟨⟨⟨Or.inl hb, hN.mono fun x h => (Toolkit.pow_two_mul_eq_sq combine h).1⟩, hD⟩, hG⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [hs t hN.self_of_nhds, mul_zpow, ← mul_assoc e]

theorem rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_real : rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_complex : rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

omit [CharZero 𝕜] in
/-- #55: the product of two binomials is expanded inside a power. -/
theorem rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.conditions rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.body
      rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.result rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.integrals := by
  intro env _ t hF
  simp [rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "u" = u at *
  obtain ⟨hN, hE⟩ := hF
  have hs (x : 𝕜) (hx : P.powDefined x n) :
      a * c * e + (b * c + a * d) * e * P.pow x n + b * d * e * P.pow x (2 * n) =
        e * (a + b * P.pow x n) * (c + d * P.pow x n) := by
    rw [(Toolkit.pow_two_mul_eq_sq combine hx).2]
    ring
  refine ⟨⟨⟨hN, hN.mono fun x h => (Toolkit.pow_two_mul_eq_sq combine h).1⟩, (hN.and hE).mono fun x h =>
    (hs x h.1).symm ▸ h.2⟩, fun Φ h1 => ?_⟩
  rwa [hs t hN.self_of_nhds] at h1

theorem rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_holds_real : rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.HoldsForAllExponents .real :=
  rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_holds_complex : rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.HoldsForAllExponents .complex :=
  rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

omit [CharZero 𝕜] in
/-- #56: `(a + b x^n) / (c + d x^n) = b / d` when `b c = a d`, inside a power. -/
theorem rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.conditions rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.body
      rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.result rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "u" = u at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hrel, hd⟩ := hcs
  obtain ⟨⟨-, hC⟩, hE⟩ := hF
  have hC0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hC.self_of_nhds
  have hs : e * (a + b * P.pow t n) * (c + d * P.pow t n)⁻¹ = b * e * d⁻¹ := by
    have key : a + b * P.pow t n = b * d⁻¹ * (c + d * P.pow t n) := by
      field_simp
      linear_combination -hrel
    rw [key]
    field_simp
  have hE := hE.self_of_nhds
  rw [hs] at hE ⊢
  intro Φ h1
  refine ⟨⟨Or.inl hd, hE⟩, ?_⟩
  convert h1.const_mul (P.pow (b * e * d⁻¹) p) using 1
  ring

theorem rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_real : rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_complex : rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #57: at `b = c = d = e = n = 1`, `p = 1/2`, `a = u = 0` and `x = -2` the integrand contains
`(x / (1 + x))^(1/2)`, a power of `2`, but the integral contains `x^(1/2)`. -/
theorem rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_not_holds_real : ¬rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "p" then 1 / 2 else if s = "a" ∨ s = "u" then 0 else 1
  have hcs : ∀ c ∈ rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real]
  have hF : ∀ᶠ v in 𝓝 (-2 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v)
      rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.body := by
    have hn : ∀ᶠ x in 𝓝 (-2 : ℝ), x ≠ 0 ∧ 1 + x ≠ 0 :=
      (continuousAt_id.eventually_ne (by norm_num)).and
        ((continuousAt_const.add continuousAt_id).eventually_ne (by norm_num))
    simp only [rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real,
      Function.update]
    simp
    refine ⟨⟨hn.mono fun x h => Or.inr ⟨h.1, 1, by simp⟩, hn.mono fun x h =>
      Or.inr (Or.inr ⟨h.2, -1, by simp⟩)⟩, ?_⟩
    filter_upwards [Iio_mem_nhds (show (-2 : ℝ) < -1 by norm_num)] with x hx
    have hx : x < -1 := hx
    have h1 : (1 + x)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
    rw [← Real.rpow_neg_one] at h1
    exact Or.inl (mul_pos_of_neg_of_neg (by linarith) h1)
  have hI := ((h env hcs (-2) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real,
    Function.update] at hI
  have hk := Toolkit.not_intCast_of_not_dvd (𝕜 := ℝ) (x := 2⁻¹) 1 2 (by norm_num) (by norm_num)
  exact hI.1.2.elim (by norm_num) hk

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_not_holds_complex : ¬rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "p" then 1 / 2 else if s = "a" ∨ s = "u" then 0 else 1
  have hcs : ∀ c ∈ rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex]
  have hF : ∀ᶠ v in 𝓝 (-2 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.body := by
    have hn : ∀ᶠ x in 𝓝 (-2 : ℂ), x ≠ 0 ∧ 1 + x ≠ 0 :=
      (continuousAt_id.eventually_ne (by norm_num)).and
        ((continuousAt_const.add continuousAt_id).eventually_ne (by norm_num))
    simp only [rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
      Function.update]
    simp
    refine ⟨⟨hn.mono fun x h => Or.inr ⟨h.1, 1, by simp⟩, hn.mono fun x h =>
      Or.inr (Or.inr ⟨h.2, -1, by simp⟩)⟩, ?_⟩
    have hc : ContinuousAt (fun x : ℂ => x * (1 + x)⁻¹) (-2) :=
      continuousAt_id.mul ((continuousAt_const.add continuousAt_id).inv₀ (by norm_num))
    filter_upwards [hc.eventually (Complex.isOpen_slitPlane.eventually_mem (by norm_num))] with x hx
    rw [← Complex.cpow_neg_one] at hx
    exact Or.inl hx
  have hI := ((h env hcs (-2) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
    Function.update] at hI
  have hk := Toolkit.not_intCast_of_not_dvd (𝕜 := ℂ) (x := 2⁻¹) 1 2 (by norm_num) (by norm_num)
  exact hI.1.2.elim (by simp [Complex.mem_slitPlane_iff]) hk

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting_holds_complex_integer_exponents : rubi01_04_01Rule034TwoFunctionPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting, rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting_holds_complex : rubi01_04_01Rule034TwoFunctionPowersRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting, rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting_holds_real : rubi01_04_01Rule034TwoFunctionPowersRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting, rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting_holds_real_integer_exponents : rubi01_04_01Rule034TwoFunctionPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting, rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting, rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_complex : rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting, rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_real : rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting, rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_real_integer_exponents : rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting, rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting, rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_complex : rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting, rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_real : rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting, rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_real_integer_exponents : rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting, rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_holds_complex_integer_exponents : rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_holds_complex : rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_holds_real : rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_holds_real_integer_exponents : rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting.conditions rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting.body rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting.result rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "v" = v, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨-, ⟨k1, hi1⟩, Hg1, ⟨k2, hi2⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = -(k1 : 𝕜) + (k2 : 𝕜) + 1 / 2 := by linear_combination hi2
  obtain ⟨H6, H7⟩ := hF
  have hr1 := L.root_of_half _ _ (-k1 + k2 + 1) H6 (by push_cast; ring)
  have hz1 : a ^ (-k1 + k2) = a ^ k2
      * (a ^ k1)⁻¹ := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) H2 1 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : v ^ (-k1 + k2) = v ^ k2
      * (v ^ k1)⁻¹ := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) H3 1 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (a * v) ^ (-k1 + k2) = a ^ k2 * (a ^ k1)⁻¹ * (v ^ k2 * (v ^ k1)⁻¹) := by
    rw [show a * v = a * v by ring, mul_zpow, hz1, hz2]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a * v) (e := -(k1 : 𝕜) + (k2 : 𝕜) + 1 / 2) (r := I.root (a * v) 2
      * (a ^ k2 * (a ^ k1)⁻¹ * (v ^ k2 * (v ^ k1)⁻¹))) (-k1 + k2) H6
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ k1 H7 (by ring)
  have hz3 : b ^ (k1 - 1) = b ^ k1
      * b⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz4 : v ^ (k1 - 1) = v ^ k1
      * v⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb2 : (b * v) ^ (k1 - 1) = b ^ k1 * b⁻¹ * (v ^ k1 * v⁻¹) := by
    rw [show b * v = b * v by ring, mul_zpow, hz3, hz4]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := b * v) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (b * v) 2 * (b ^ k1
      * b⁻¹ * (v ^ k1 * v⁻¹))) (k1 - 1) H7
      (by push_cast; ring) (by rw [hb2])
  have hz5 : a ^ (-k1 + k2 + 1) = a ^ k2 * (a ^ k1)⁻¹
      * a := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) H2 1 (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := a) (e := -(k1 : 𝕜) + (k2 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := a ^ k2
      * (a ^ k1)⁻¹ * a) (-k1 + k2 + 1) (H2)
      (by push_cast; ring) (hz5)
  have hp4 := L.pow_eq_of_zpow_eq (v := b) (e := (k1 : 𝕜) - 1 / 2 + -1 * 1 * 2⁻¹) (r := b ^ k1
      * b⁻¹) (k1 - 1) (H4)
      (by push_cast; ring) (hz3)
  have hp5 := L.pow_eq_of_zpow_eq (v := v) (e := -(k1 : 𝕜) + (k2 : 𝕜) + 1 / 2 + ((k1 : 𝕜) - 1 / 2)) (r := v ^ k2) k2 (H3)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨hp5.1, ⟨⟨⟨hp3.1, hp4.1⟩, hr2⟩, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))⟩, ?_⟩
  have hx1 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : v ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx3 : I.root (a * v) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hs1 := L.root_sq _ hr1
  generalize I.root (a * v) 2 = X1 at *
  generalize a ^ k2 = X2 at *
  generalize a ^ k1 = X3 at *
  generalize v ^ k2 = X4 at *
  generalize v ^ k1 = X5 at *
  generalize I.root (b * v) 2 = X6 at *
  generalize b ^ k1 = X7 at *
  have hd_hs1 : v ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : a = X1 ^ 2 / v := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  field_simp

theorem rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting_holds_real : rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting.HoldsForAllExponents .real := rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting_holds_complex : rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting.HoldsForAllExponents .complex := rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting.conditions rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting.body rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting.result rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "v" = v, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨-, ⟨k1, hi1⟩, -, ⟨k2, hi2⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : m = -(k1 : 𝕜) + (k2 : 𝕜) - 1 / 2 := by linear_combination hi2
  obtain ⟨H6, H7⟩ := hF
  have hr1 := L.root_of_half _ _ (-k1 + k2) H6 (by push_cast; ring)
  have hz1 : a ^ (-k1 + k2 - 1) = a ^ k2 * (a ^ k1)⁻¹
      * a⁻¹ := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) H2 1 (-1) (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz2 : v ^ (-k1 + k2 - 1) = v ^ k2 * (v ^ k1)⁻¹
      * v⁻¹ := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) H3 1 (-1) (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (a * v) ^ (-k1 + k2 - 1) = a ^ k2 * (a ^ k1)⁻¹ * a⁻¹ * (v ^ k2 * (v ^ k1)⁻¹
      * v⁻¹) := by
    rw [show a * v = a * v by ring, mul_zpow, hz1, hz2]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a * v) (e := -(k1 : 𝕜) + (k2 : 𝕜) - 1 / 2) (r := I.root (a * v) 2
      * (a ^ k2 * (a ^ k1)⁻¹ * a⁻¹ * (v ^ k2 * (v ^ k1)⁻¹ * v⁻¹))) (-k1 + k2 - 1) H6
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ (k1 + 1) H7 (by push_cast; ring)
  have hb2 : (b * v) ^ k1 = b ^ k1 * v ^ k1 := by
    rw [show b * v = b * v by ring, mul_zpow]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := b * v) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (b * v) 2 * (b ^ k1
      * v ^ k1)) k1 H7
      (by ring) (by rw [hb2])
  have hp3 := L.pow_eq_of_zpow_eq (v := a) (e := -(k1 : 𝕜) + (k2 : 𝕜) - 1 / 2 + -1 * 1 * 2⁻¹) (r := a ^ k2
      * (a ^ k1)⁻¹ * a⁻¹) (-k1 + k2 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz3 : b ^ (k1 + 1) = b ^ k1
      * b := zpow_eq_of_exponent_shift (n := k1) H4 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := b) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := b ^ k1 * b) (k1 + 1) (H4)
      (by push_cast; ring) (hz3)
  have hp5 := L.pow_eq_of_zpow_eq (v := v) (e := -(k1 : 𝕜) + (k2 : 𝕜) - 1 / 2 + ((k1 : 𝕜) + 1 / 2)) (r := v ^ k2) k2 (H3)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨hp5.1, ⟨⟨⟨hp3.1, hp4.1⟩, hr1⟩, hr2, (L.root_ne_zero hr2 (L.pow.ne_zero _ _ H7))⟩, ?_⟩
  have hx1 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : v ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx3 : I.root (b * v) 2 ≠ 0 := (L.root_ne_zero hr2 (L.pow.ne_zero _ _ H7))
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ hr2
  generalize I.root (a * v) 2 = X1 at *
  generalize a ^ k2 = X2 at *
  generalize a ^ k1 = X3 at *
  generalize v ^ k2 = X4 at *
  generalize v ^ k1 = X5 at *
  generalize I.root (b * v) 2 = X6 at *
  generalize b ^ k1 = X7 at *
  have hd_hs1 : v ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : a = X1 ^ 2 / v := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  have hd_hs2 : v ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : b = X6 ^ 2 / v := (eq_div_iff hd_hs2).2 (by linear_combination -hs2)
  field_simp

theorem rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting_holds_real : rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting.HoldsForAllExponents .real := rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting_holds_complex : rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting.HoldsForAllExponents .complex := rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting.conditions rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting.body rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting.result rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "v" = v, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨-, -, ⟨k1, hi1⟩, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a) (e := -n + (k1 : 𝕜) + n) (r := a ^ k1) k1 (H2)
      (by ring) (rfl)
  have hb1 : (a * v) ^ k1 = a ^ k1 * v ^ k1 := by
    rw [show a * v = a * v by ring, mul_zpow]
  have hp2 := L.shift (v := a * v) (e := n) (r := (P.pow (a * v) (-n + (k1 : 𝕜)))⁻¹ * (a ^ k1
      * v ^ k1)) (-1) k1 H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := v) (e := -n + (k1 : 𝕜) + n) (r := v ^ k1) k1 (H3)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨hp3.1, ⟨⟨hp1.1, H6⟩, hp2.1,
      mul_ne_zero (inv_ne_zero ((L.pow_ne H5))) (mul_ne_zero ((zpow_ne_zero k1 H2)) ((zpow_ne_zero k1 H3)))⟩, ?_⟩
  have hx1 : P.pow (a * v) (-n + (k1 : 𝕜)) ≠ 0 := (L.pow_ne H5)
  have hx2 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx3 : v ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  generalize P.pow (b * v) n = X1 at *
  generalize P.pow (a * v) (-n + (k1 : 𝕜)) = X2 at *
  generalize a ^ k1 = X3 at *
  generalize v ^ k1 = X4 at *
  field_simp

theorem rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting_holds_real : rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting.HoldsForAllExponents .real := rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting_holds_complex : rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting.HoldsForAllExponents .complex := rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
