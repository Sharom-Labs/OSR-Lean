module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01.Lemmas
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MiscellaneousAlgebraic
public import OSR.Toolkit.WeightedRecurrence
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate : CalculusRule := {rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting with
  id := rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting.id ++ "Nondegenerate", conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)), .int (.var "p")] ++ [.ne (.var "d") (.int 0),.ne (.var "e") (.int 0)]}

def rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate : CalculusRule := {rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting with
  id := rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting.id ++ "Nondegenerate", conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int (2))) (.var "C"))) (.int (0)), .ge (.int (-1)) (.var "m")] ++ [.ne (.var "b") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

omit [CharZero K] in
theorem rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate.body rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i1 : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate,rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,Condition.Holds] at rel
  have hd := gs rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate,rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,Condition.Holds] at hd
  have he := gs rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate.conditions[3] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate,rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,Condition.Holds] at he
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate,rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate,rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,hp,hq] at source
  have vq := (I.toInt?_eq _ _).1 hq
  have sumpq : I.toInt? ((env "p")+(env "q"))=some (jp+jq) := (I.toInt?_eq _ _).2 (by rw [vp,vq];push_cast;ring)
  project [rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate,rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,hp,hq,sumpq] at source ⊢
  have fac := quadratic_eq_mul_linear_of_root (env "a") (env "b") (env "c") (env "d") (env "e") z hd he rel
  have parts (h : jp<0) : env "d"+env "e"*z≠0 ∧ env "a"*(env "d")⁻¹+env "c"*(env "e")⁻¹*z≠0 := by
    have hh : env "a"+env "b"*z+env "c"*z^2≠0 := by grind
    rw [fac] at hh
    exact ⟨left_ne_zero_of_mul hh,right_ne_zero_of_mul hh⟩
  obtain ⟨dom,val⟩ := zpow_add_with_base_ne_zero (env "d"+env "e"*z) jp jq (fun h => (parts h).1) (by grind)
  rw [fac,mul_zpow,val]
  grind

theorem rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_weightedRecurrenceStep _)

omit [CharZero K] in
theorem rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate.conditions rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate.body rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate.integrals[0].2 _root_.OSR.Toolkit.reciprocalOfBSquared := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i1 : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate,rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,_root_.OSR.Toolkit.reciprocalOfBSquared,Condition.Holds] at rel
  have hb := gs rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate,rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,_root_.OSR.Toolkit.reciprocalOfBSquared,Condition.Holds] at hb
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate,rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,_root_.OSR.Toolkit.reciprocalOfBSquared,hm] at source
  have vm := (I.toInt?_eq _ _).1 hm
  have summ1 : I.toInt? ((env "m")+1)=some (jm+(1:ℤ)) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  project [rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate,rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,_root_.OSR.Toolkit.reciprocalOfBSquared,hm,summ1] at source ⊢
  have fac := quadratic_factor_of_linear_root (env "a") (env "b") (env "A") (env "B") (env "C") (env "v") rel
  obtain ⟨dom,val⟩ := zpow_add_with_base_ne_zero (env "a"+env "b"*env "v") jm 1 (by grind) (by omega)
  rw [val,zpow_one]
  refine ⟨hb,?_,?_⟩
  · grind
  · field_simp [hb]
    linear_combination w*(env "a"+env "b"*env "v")^jm*fac

theorem rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate_holds_real_integer_exponents : rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfBSquared) (by decide) (rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate_holds_complex_integer_exponents : rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate.Holds .complex := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfBSquared) (by decide) (rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate_weightedRecurrenceStep _)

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.1.7 #6 when 2 b1 b2 n (p + 1) ≠ 0 -/
def rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate : CalculusRule where
  id := "integration.rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a1", "b1", "a2", "b2", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 7230
  description := "RUBI 1.1.1.7 #6 when 2 b1 b2 n (p + 1) ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:6" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#6"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.7 #6** with `2 b1 b2 n (p + 1) ≠ 0`. -/
theorem rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate.conditions rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate.body rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate.result := by
  intro env hc t hF
  have hW : (2 * env "b1" * env "b2" * env "n" * (env "p" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "a2" * env "b1" + env "a1" * env "b2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h2 : env "m" + -1 * 2 * env "n" + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate, Defined, eval, hkp] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkm : I.toInt? (env "m") = some (2 * j - 1) :=
    (I.toInt?_eq _ _).2 (by rw [show env "m" = 2 * env "n" - 1 by linear_combination h2, hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate.body →
      (2 * j - 1 < 0 → w ≠ 0) ∧ (q < 0 → (env "a1" + env "b1" * w ^ j) ≠ 0) ∧ (q < 0 → (env "a2" + env "b2" * w ^ j) ≠ 0) := by
    intro w h
    simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate, Defined, eval, hkm, hkn, hkp] at h
    exact ⟨fun hj => h.1.1 (by omega), h.1.2.2, h.2.2⟩
  have hDG : ∀ w, (2 * j - 1 < 0 → w ≠ 0) → (q < 0 → (env "a1" + env "b1" * w ^ j) ≠ 0) → (q < 0 → (env "a2" + env "b2" * w ^ j) ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate.result := by
    intro w h1 h2 h3
    simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate, Defined, eval, hkn, hkp1, Toolkit.toInt_neg_one, hW]
    exact ⟨⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩, fun h => h1 (by omega),
      fun h => h3 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2.1 (hD w hw).2.2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate.result =
        (env "a1" + env "b1" * w ^ j) ^ (q + 1) * (env "a2" + env "b2" * w ^ j) ^ (q + 1) * (2 * env "b1" * env "b2" * env "n" * (env "p" + 1))⁻¹ := by
      intro w
      simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate, eval, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate.body =
        t ^ (2 * j - 1) * (env "a1" + env "b1" * t ^ j) ^ q * (env "a2" + env "b2" * t ^ j) ^ q := by
      simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate, eval, hkm, hkn, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate.result) =
        fun w => (env "a1" + env "b1" * w ^ j) ^ (q + 1) * (env "a2" + env "b2" * w ^ j) ^ (q + 1) * (2 * env "b1" * env "b2" * env "n" * (env "p" + 1))⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hu1 : (env "a1" + env "b1" * t ^ j) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2.1 (by omega))
      · exact Or.inr (by omega)
    have hu10 : (env "a1" + env "b1" * t ^ j) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hu2 : (env "a2" + env "b2" * t ^ j) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2.2 (by omega))
      · exact Or.inr (by omega)
    have hu20 : (env "a2" + env "b2" * t ^ j) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2.2 h)
      · exact Or.inr (by omega)
    have key : t ^ (j - 1) * t ^ j = t ^ (2 * j - 1) := by
      rw [← zpow_add' (Or.inr (Or.inl (by omega)))]
      congr 1
      ring
    have hin1 : HasDerivAt (fun w => env "a1" + env "b1" * w ^ j)
        (env "b1" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b1")).const_add (env "a1")
    have hin2 : HasDerivAt (fun w => env "a2" + env "b2" * w ^ j)
        (env "b2" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b2")).const_add (env "a2")
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hu1) hin1).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hu2) hin2)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hu10, Toolkit.zpow_add_one_of _ _ hu20]
    generalize (env "a1" + env "b1" * t ^ j) ^ q = X1
    generalize (env "a2" + env "b2" * t ^ j) ^ q = X2
    generalize t ^ (j - 1) = R at key ⊢
    generalize t ^ (2 * j - 1) = M at key ⊢
    generalize t ^ j = T at key ⊢
    simp only [hn, hp] at hW ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hW]
    linear_combination (((q : 𝕜) + 1) * j * X1 * X2 * R) * h1 +
      (((q : 𝕜) + 1) * j * X1 * X2 * 2 * env "b1" * env "b2") * key

theorem rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate_holds_real_integer_exponents : rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate.Holds .real :=
  rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate_holds_complex_integer_exponents : rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate.Holds .complex :=
  rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open Calculus

/-- RUBI 1.4.1, Toolkit.Statements.Helpers.integrationRecovered_source rule 26 (OSR legacy ID). -/
def rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm : CalculusRule := { rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07 with
  id := "integration.rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm"
  legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:26"
  priority := 102050
  description := "RUBI 1.4.1, source rule 26 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:26"
    "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#26" "61e9c18ea248061cd83c67882f7c91a73cef912d",
  conditions := rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07.conditions ++
    [.ne (.var "m") (.int 0), .ne (.var "a1") (.int 0), .ne (.var "b1") (.int 0), .ne (.var "n") (.int 0), .ne (.var "p") (.int 0), .ne (.var "a2") (.int 0), .ne (.var "b2") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting _root_.OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting _root_.OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting
  _root_.OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting _root_.OSR.Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting _root_.OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- If `a z (2 c - z) / c^2` has a power, so have the factors `z` and `a (2 c - z) / c^2`. -/
theorem Section01_04_01.real_powDefined_factors_of_powDefined_mul (a c z p : ℝ) (ha : FieldInterpretation.real.lt 0 a) (hc : FieldInterpretation.real.lt 0 c)
    (h : PowerExtension.real.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p) :
    FieldInterpretation.real.lt 0 (a * c⁻¹) ∧ PowerExtension.real.powDefined z p ∧
      PowerExtension.real.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p := by
  simp only [FieldInterpretation.real] at ha hc ⊢
  refine ⟨by positivity, ?_⟩
  have hr : 0 < a * (c ^ 2)⁻¹ := by positivity
  rcases h with h | ⟨h0, k, hk⟩
  · have hz : 0 < z := by
      by_contra hz
      push Not at hz
      have : 0 ≤ a * (c ^ 2)⁻¹ * (2 * c - z) := mul_nonneg hr.le (by linarith)
      linarith [mul_nonpos_of_nonpos_of_nonneg hz this]
    exact ⟨Or.inl hz, Or.inl (pos_of_mul_pos_right h hz.le)⟩
  · exact ⟨Or.inr ⟨left_ne_zero_of_mul h0, k, hk⟩, Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩⟩

theorem Section01_04_01.complex_powDefined_factors_of_powDefined_mul (a c z p : ℂ) (ha : FieldInterpretation.complex.lt 0 a)
    (hc : FieldInterpretation.complex.lt 0 c)
    (h : PowerExtension.complex.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p) :
    FieldInterpretation.complex.lt 0 (a * c⁻¹) ∧ PowerExtension.complex.powDefined z p ∧
      PowerExtension.complex.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p := by
  obtain ⟨a, ha', rfl⟩ : ∃ r : ℝ, 0 < r ∧ a = r := ⟨a.re, ha.2.2, Complex.ext rfl ha.2.1⟩
  obtain ⟨c, hc', rfl⟩ : ∃ r : ℝ, 0 < r ∧ c = r := ⟨c.re, hc.2.2, Complex.ext rfl hc.2.1⟩
  have hr : 0 < a * (c ^ 2)⁻¹ := by positivity
  have e1 : (a : ℂ) * ((c : ℂ) ^ 2)⁻¹ = ((a * (c ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have e2 : (a : ℂ) * (c : ℂ)⁻¹ = ((a * c⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [e1] at h ⊢
  rw [e2]
  generalize a * (c ^ 2)⁻¹ = r at *
  refine ⟨⟨rfl, rfl, Complex.zero_re ▸ mul_pos ha' (inv_pos.2 hc')⟩, ?_⟩
  rcases h with h | ⟨h0, k, hk⟩
  · have hw {w z : ℂ} (hs : z + w = 2 * c) (h : z * (r * w) ∈ Complex.slitPlane) :
        z ∈ Complex.slitPlane := by
      by_contra hz
      simp only [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hz
      have h1 := congrArg Complex.re hs
      have h2 := congrArg Complex.im hs
      simp [hz.2] at h1 h2
      rw [Complex.mem_slitPlane_iff] at h
      simp [hz.2, h2] at h
      have : 0 ≤ r * w.re := mul_nonneg hr.le (by linarith [hz.1])
      nlinarith [mul_nonneg (neg_nonneg.2 hz.1) this]
    have h1 := hw (w := 2 * c - z) (z := z) (by ring) h
    have h2 := hw (w := z) (z := 2 * c - z) (by ring) (by convert h using 1; ring)
    refine ⟨Or.inl h1, Or.inl ?_⟩
    rw [Complex.mem_slitPlane_iff] at h2 ⊢
    simpa [hr, hr.ne'] using h2
  · exact ⟨Or.inr ⟨left_ne_zero_of_mul h0, k, hk⟩, Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩⟩

theorem Section01_04_01.complex_sq_pos_and_neg_div_pos (a d s : ℂ) (ha : FieldInterpretation.complex.lt 0 a)
    (hd : FieldInterpretation.complex.lt d 0) (hs : FieldInterpretation.complex.lt 0 s) :
    FieldInterpretation.complex.lt 0 (a ^ 2) ∧ FieldInterpretation.complex.lt 0 (-(d * s⁻¹)) ∧
      a ≠ 0 ∧ d ≠ 0 ∧ s ≠ 0 := by
  obtain ⟨a, ha', rfl⟩ : ∃ r : ℝ, 0 < r ∧ a = r := ⟨a.re, ha.2.2, Complex.ext rfl ha.2.1⟩
  obtain ⟨d, hd', rfl⟩ : ∃ r : ℝ, r < 0 ∧ d = r := ⟨d.re, hd.2.2, Complex.ext rfl hd.1⟩
  obtain ⟨s, hs', rfl⟩ : ∃ r : ℝ, 0 < r ∧ s = r := ⟨s.re, hs.2.2, Complex.ext rfl hs.2.1⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := Toolkit.sq_pos_and_neg_div_pos_of_signs a d s ha' hd' hs'
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
  exact ⟨⟨rfl, Complex.ofReal_im _, h1⟩, ⟨rfl, Complex.ofReal_im _, h2⟩,
    by exact_mod_cast h3, by exact_mod_cast h4, by exact_mod_cast h5⟩

/-- A positive constant factor comes out of a power. -/
theorem Section01_04_01.real_pow_pos_mul (r z p : ℝ) (hr : FieldInterpretation.real.lt 0 r)
    (h : PowerExtension.real.powDefined (r * z) p) : PowerExtension.real.powDefined z p ∧
      PowerExtension.real.pow (r * z) p = PowerExtension.real.pow r p * PowerExtension.real.pow z p ∧
      PowerExtension.real.powDefined r⁻¹ (-p) ∧ PowerExtension.real.pow r⁻¹ (-p) = PowerExtension.real.pow r p := by
  simp only [FieldInterpretation.real] at hr
  refine ⟨?_, ?_, Or.inl (inv_pos.2 hr), ?_⟩
  · rcases h with h | ⟨h0, k, hk⟩
    · exact Or.inl (pos_of_mul_pos_right h hr.le)
    · exact Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩
  · rcases h with h | ⟨h0, k, rfl⟩
    · exact Real.mul_rpow hr.le (pos_of_mul_pos_right h hr.le).le
    · simp only [PowerDerivativeLaws.real.pow_int, mul_zpow]
  · change r⁻¹ ^ (-p) = r ^ p
    rw [Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]

theorem Section01_04_01.complex_pow_pos_mul (r z p : ℂ) (hr : FieldInterpretation.complex.lt 0 r)
    (h : PowerExtension.complex.powDefined (r * z) p) : PowerExtension.complex.powDefined z p ∧
      PowerExtension.complex.pow (r * z) p = PowerExtension.complex.pow r p * PowerExtension.complex.pow z p ∧
      PowerExtension.complex.powDefined r⁻¹ (-p) ∧
      PowerExtension.complex.pow r⁻¹ (-p) = PowerExtension.complex.pow r p := by
  obtain ⟨r, hr', rfl⟩ : ∃ s : ℝ, 0 < s ∧ r = s := ⟨r.re, hr.2.2, Complex.ext rfl hr.2.1⟩
  have hz := right_ne_zero_of_mul (PowerDerivativeLaws.complex.ne_zero _ _ h)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  have hs : (r : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hr')
  refine ⟨?_, ?_, Or.inl (by rw [← Complex.ofReal_inv]; exact Or.inl (by simpa using hr')), ?_⟩
  · rcases h with h | ⟨-, k, hk⟩
    · refine Or.inl ?_
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simpa [hr', hr'.ne'] using h
    · exact Or.inr ⟨hz, k, hk⟩
  · change ((r : ℂ) * z) ^ p = (r : ℂ) ^ p * z ^ p
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hz), Complex.cpow_def_of_ne_zero hr0,
      Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hr' hz, ← Complex.exp_add,
      Complex.ofReal_log hr'.le]
    ring_nf
  · change ((r : ℂ)⁻¹) ^ (-p) = (r : ℂ) ^ p
    rw [Complex.inv_cpow _ _ (Complex.mem_slitPlane_iff_arg.1 hs).1, Complex.cpow_neg, inv_inv]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting _root_.OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting _root_.OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting
  _root_.OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting _root_.OSR.Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting _root_.OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #2: `a + b x + c x^2 = (d + e x) (a / d + c x / e)` when `c d^2 - b d e + a e^2 = 0`. -/
theorem rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate.body
      rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate.result rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q, env "u" = u at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hL, hA⟩ := hF
  have hs (x : 𝕜) : a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    field_simp
    linear_combination -x * hrel
  simp only [hs] at *
  refine ⟨⟨hL.mono fun x h => K.defined_of_eq_add_int k h (add_comm _ _), ⟨Or.inl hd, Or.inl he⟩,
    hA.mono fun x h => K.int_defined _ _ (right_ne_zero_of_mul (K.ne_zero _ _ h))⟩,
    fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [K.pow_eq_pow_mul_zpow k (K.ne_zero _ _ hL.self_of_nhds) (add_comm _ _), K.pow_int, K.pow_int, mul_zpow]
  ring

theorem rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_real : rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts : rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex : rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- #16: `A + B v + C v^2` has the factor `a + b v` when `A b^2 - a b B + a^2 C = 0`. -/
theorem rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate.conditions rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate.body
      rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate.result rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "u" = u, env "v" = v, env "A" = A, env
    "B" = B, env "C" = C at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, -, hb⟩ := hcs
  have hA0 := K.ne_zero _ _ hF
  refine ⟨K.defined_add_one hF, fun Φ h1 => ⟨Or.inl (pow_ne_zero 2 hb), ?_⟩⟩
  have key : A + B * v + C * v ^ 2 =
      (b ^ 2)⁻¹ * ((a + b * v) * (b * B + -(a * C) + b * C * v)) := by
    rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 2 hb)]
    linear_combination hrel
  convert h1.const_mul (b ^ 2)⁻¹ using 1
  rw [K.pow_add_one m hA0, key]
  ring

theorem rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate_holds_real : rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate_holds_off_all_cuts : rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting_holds_complex_integer_exponents : rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting, rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting_holds_off_all_cuts : rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting.HoldsOffAllCuts .complex :=
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting, rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting_holds_real : rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting, rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting_holds_real_integer_exponents : rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting, rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting_holds_complex_integer_exponents : rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting, rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting_holds_off_all_cuts : rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting.HoldsOffAllCuts .complex :=
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting, rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting_holds_complex : rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting_holds_off_all_cuts

theorem OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting_holds_real : rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting, rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting_holds_real_integer_exponents : rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting, rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07_holds_complex_integer_exponents : rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h6 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07_holds_real_integer_exponents : rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h6 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm_holds_complex_integer_exponents : rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h6 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm_holds_real_integer_exponents : rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      have h6 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07Nondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting.conditions rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting.body rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting.result rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "Fx" = Fx at *
  obtain ⟨⟨k1, rfl⟩, -, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + n * (k1 : 𝕜)) (r := P.pow x m
      * P.pow x n ^ k1) 1 k1 0 H6 H7
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * P.pow x n = (P.pow x n * b + a) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H7)
  have hn2 : b + a * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show b + a * (P.pow x n)⁻¹ = ((P.pow x n
        * b + a)) / (P.pow x n) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H7))
  have hz1 : P.pow x n ^ (-k1) = (P.pow x n ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H7) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := b + a * (P.pow x n)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x n
      * b + a) ^ k1 * (P.pow x n ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show b + a * (P.pow x n)⁻¹ = (P.pow x n * b + a)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨hp1.1, hp2.1, hp4.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H7))
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize X2 ^ k1 = X3 at *
  generalize (X2 * b + a) ^ k1 = X4 at *
  field_simp

theorem rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting_holds_real : rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting.HoldsForAllExponents .real := rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting_holds_off_all_cuts : rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting.HoldsOffAllCuts .complex := rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting_holds_complex : rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting_holds_off_all_cuts

theorem rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting.conditions rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting.body rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting.result rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "v" = v, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : b = a * d / c := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have hz1 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H6 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := a + a * d / c * v) (e := (k1 : 𝕜)) (r := a ^ k1 * (c + d * v) ^ k1
      * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a + a * d / c * v = a * (c + d * v) * c ^ (-1 : ℤ) by (field_simp), mul_zpow,
          mul_zpow, ← zpow_mul c, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn1 : a * d / c * d⁻¹ ≠ 0 := by
    rw [show a * d / c * d⁻¹ = (a) / (c) by (field_simp)]
    exact div_ne_zero (H2) (H6)
  have hp2 := L.pow_eq_of_zpow_eq (v := a * d / c * d⁻¹) (e := (k1 : 𝕜)) (r := a ^ k1 * (c ^ k1)⁻¹) k1 (hn1)
      (by ring) (by
      rw [show a * d / c * d⁻¹ = a * c ^ (-1 : ℤ) by (field_simp), mul_zpow, ← zpow_mul c,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hb1 : (c + d * v) ^ k1 = (c + d * v) ^ k1 := rfl
  have hp3 := L.shift (v := c + d * v) (e := (k1 : 𝕜) + n) (r := P.pow (c + d * v) n * (c + d
      * v) ^ k1) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨hp3.1, ⟨H7, hp2.1⟩, ?_⟩
  ring

theorem rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_real : rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting.HoldsForAllExponents .real := rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_off_all_cuts : rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting.HoldsOffAllCuts .complex := rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting.conditions rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting.body rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting.result rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "n" = n, env "m" = m, env "c" = c,
      env "d" = d, env "q" = q, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, hq1, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : a = b * d / c := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hn1 : d * (b * d / c)⁻¹ ≠ 0 := by
    rw [show d * (b * d / c)⁻¹ = (c) / (b) by (field_simp)]
    exact div_ne_zero (H6) (H3)
  have hz1 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := d * (b * d / c)⁻¹) (e := (k1 : 𝕜)) (r := c ^ k1 * (b ^ k1)⁻¹) k1 (hn1)
      (by ring) (by
      rw [show d * (b * d / c)⁻¹ = c * b ^ (-1 : ℤ) by (field_simp), mul_zpow, ← zpow_mul b,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hp3 := L.shift (v := x) (e := n * (k1 : 𝕜)) (r := P.pow x n ^ k1) k1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H12 ⊢
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H9)
  have hn2 : P.pow x n * c + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show c + d * (P.pow x n)⁻¹ = (P.pow x n * c + d)
        * (1 / P.pow x n) by (generalize P.pow x n = X1 at *; field_simp), h, zero_mul])
  have hz2 : P.pow x n ^ (-k1) = (P.pow x n ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H9) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := c + d * (P.pow x n)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x n
      * c + d) ^ k1 * (P.pow x n ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show c + d * (P.pow x n)⁻¹ = (P.pow x n * c + d)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k1 = -k1 by ring, hz2])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H6 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (b * d / c + b * P.pow x n) ^ k1 = b ^ k1 * (P.pow x n * c + d) ^ k1 * (c ^ k1)⁻¹ := by
    rw [show b * d / c + b * P.pow x n = b * (P.pow x n * c + d)
        * c ^ (-1 : ℤ) by (generalize P.pow x n = X1 at *; field_simp; ring), mul_zpow, mul_zpow,
        ← zpow_mul c, show (-1 : ℤ) * k1 = -k1 by ring, hz3]
  have hp5 := L.shift (v := b * d / c + b * P.pow x n) (e := m + (k1 : 𝕜)) (r := P.pow (b
      * d / c + b * P.pow x n) m * (b ^ k1 * (P.pow x n * c + d) ^ k1 * (c ^ k1)⁻¹)) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2]
  have hn3 : b * d / c ≠ 0 := by
    rw [show b * d / c = (b * d) / (c) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (H3) (H7)) (H6)
  refine ⟨⟨⟨H9, hp5.1⟩, hp3.1, (zpow_ne_zero k1 (L.pow_ne H9))⟩, ⟨hn3, hp2.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H9))
  have hx3 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
  generalize P.pow x n = X1 at *
  generalize c ^ k1 = X2 at *
  generalize b ^ k1 = X3 at *
  generalize X1 ^ k1 = X4 at *
  generalize P.pow (b * d / c + b * X1) m = X5 at *
  generalize (X1 * c + d) ^ k1 = X6 at *
  field_simp

theorem rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting_holds_real : rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting.HoldsForAllExponents .real := rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting_holds_off_all_cuts : rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting.HoldsOffAllCuts .complex := rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting_holds_complex : rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting_holds_off_all_cuts

theorem rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨hq1, Ho1, Ho2, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hs_1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x)
      * (c + d * x) := by field_simp; ring
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (-(b * c) / d ^ 2) ∧ I.lt 0 c) := by
    rcases Ho1 with h | hHo1
    · exact Or.inl h
    rcases Ho2 with h | hHo2
    · exact Or.inl h
    refine Or.inr ⟨?_, ?_⟩
    · rw [show -(b * c) / d ^ 2 = (-(b * c ^ 2) / d ^ 2) * c⁻¹ by (field_simp)]
      exact (L.lt_mul _ _ hHo1 (L.lt_inv _ hHo2))
    · exact hHo2
  have hj1 := L.conj (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x) (c + d * x) (-(b
      * c) / d ^ 2) c p hc_1 (by field_simp; ring)
  have hj1d := hj1.1.1 (by rw [← hs_1]; exact H9)
  have hp1 : P.powDefined (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p ∧ P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) p = P.pow (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x) p * P.pow (c + d * x) p :=
      ⟨H9, by rw [hs_1, hj1.2 (by rw [← hs_1]; exact H9)]⟩
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := c + d * x) (e := n + p) (r := P.pow (c + d * x) n * P.pow (c + d
      * x) p) 1 1 0 H8 hj1d.2
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp2.1, ⟨H2, H3⟩, hj1d.1⟩, ?_⟩
  ring

theorem rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts : rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsOffAllCuts .complex := rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts

theorem rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting.conditions rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting.body rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting.result rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "v" = v, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hq, ⟨hd, hb⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 : a + b * v = b * d⁻¹ * (c + d * v) := by
    field_simp
    linear_combination -hq
  rw [h3] at h1 ⊢
  obtain ⟨h4, h5, h6⟩ := L.scale _ _ m (.inr hb) h1
  have p1 := L.pow_eq_of_two_exponent_integer_shift (e := m + n) 1 1 0 h5 h2 rfl (by push_cast; ring) rfl
  rw [h6, p1.2, zpow_one, zpow_one, zpow_zero]
  exact ⟨p1.1, ⟨hd, h4⟩, by ring⟩

theorem rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_real : rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting.HoldsForAllExponents .real := rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_off_all_cuts : rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting.HoldsOffAllCuts .complex := rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
