module

public import OSR.SymbolicDerivative.ComplexLaws
public import OSR.Toolkit.HalfPowerLaws
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules001To022WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To024WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_04.StatedRules001To041
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules001To027WithPowersOfQuadratic
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.WeightedRecurrence
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.Rubi.Chapter01.Section01_02_01_01.RuleLemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.QuadraticPowers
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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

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

theorem rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_not_holds_with_principal_values :
    ¬rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate.HoldsWithPrincipalValues .complex := by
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
  have hI := ((h.reduction_at rfl env (by constants_off_cuts [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate, env, rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting]) hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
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

theorem rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_not_holds_with_principal_values :
    ¬rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsWithPrincipalValues .complex := by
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
  have hI := ((h.reduction_at rfl env (by constants_off_cuts [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, env, rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting]) hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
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
