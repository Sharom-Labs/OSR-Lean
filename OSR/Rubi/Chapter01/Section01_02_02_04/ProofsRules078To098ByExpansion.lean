module

public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules003To109AndUnreleasedRules090To091AndVersion4_16Rules007To066
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrinomialProducts
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsUnreleasedRules090To091AndVersion4_16Rules055To066ByExpansion
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate : CalculusRule := {rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion with
  id := rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.id ++ "Nondegenerate", conditions := [] ++ [.ne (.var "e") (.int 0)]}

def rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate : CalculusRule := {rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion with
  id := rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.id ++ "Nondegenerate", conditions := [.ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0))] ++ [.ne (.var "e") (.int 0)]}

def rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate : CalculusRule := {rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion with
  id := rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.id ++ "Nondegenerate", conditions := [] ++ [.ne (.var "e") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents  (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.body rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.result rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : (env "e") ≠ 0 := by
    have H := guards (rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    simpa [rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate,rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,Condition.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate,rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate,rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate,rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate,rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,Defined,eval,im,i2,i4,assignmentWithIntegralValues,guard]
    · have h := (h1.const_mul (((1:K)*((env "e")⁻¹)))).add (h2.const_mul (((-1):K)*((env "d")*((env "e")⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate,rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate,rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,Defined,eval,im,i2,i4,assignmentWithIntegralValues]
      · simplifyExpr [rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate,rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,Defined,eval,im,i2,i4]
        obtain ⟨_,hb,hr⟩ := hs
        generalize eR : I.root (env "a" + env "c"*t^4) 2 = R at hr ⊢
        generalize eB : env "d" + env "e"*t^2 = B at hb ⊢
        field_simp [hb,hr,guard]
        subst B
        ring

theorem rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.Holds .real := rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents _

theorem rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.Holds .complex := rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents _

theorem rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_of_laws_integer_exponents  (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.conditions rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.body rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.result rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : (env "e") ≠ 0 := by
    have H := guards (rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    simpa [rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Condition.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,im,i2,i4,assignmentWithIntegralValues,guard]
    · have h := (h1.const_mul (((1:K)*((env "e")⁻¹)))).add (h2.const_mul (((-1):K)*((env "d")*((env "e")⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,im,i2,i4,assignmentWithIntegralValues]
      · simplifyExpr [rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,im,i2,i4]
        obtain ⟨_,hb,hr⟩ := hs
        generalize eR : I.root (env "a" + env "b"*t^2 + env "c"*t^4) 2 = R at hr ⊢
        generalize eB : env "d" + env "e"*t^2 = B at hb ⊢
        field_simp [hb,hr,guard]
        subst B
        ring

theorem rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.Holds .real := rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_of_laws_integer_exponents _

theorem rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.Holds .complex := rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_of_laws_integer_exponents _

theorem rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents  (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.body rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.result rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : (env "e") ≠ 0 := by
    have H := guards (rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    simpa [rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate,rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,Condition.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate,rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate,rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate,rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate,rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,Defined,eval,im,i2,i4,assignmentWithIntegralValues,guard]
    · have h := (h1.const_mul ((((env "d")^2)*(((env "e")^2)⁻¹)))).add (h2.const_mul (((-1):K)*((1:K)*(((env "e")^2)⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate,rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate,rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,Defined,eval,im,i2,i4,assignmentWithIntegralValues]
      · simplifyExpr [rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate,rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,Defined,eval,im,i2,i4]
        obtain ⟨_,hb,hr⟩ := hs
        generalize eR : I.root (env "a" + env "c"*t^4) 2 = R at hr ⊢
        generalize eB : env "d" + env "e"*t^2 = B at hb ⊢
        field_simp [hb,hr,guard]
        subst B
        ring

theorem rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.Holds .real := rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents _

theorem rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.Holds .complex := rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents _

end

section
open OSR OSR.Calculus

def rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate : CalculusRule := {rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion with
  id := rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.id ++ "Nondegenerate", conditions := [.ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0))] ++ [.ne (.var "e") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "esimp" simpArgs (location)? : tactic
macro_rules
  | `(tactic| esimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "projectGuard" simpArgs "from" term : tactic
macro_rules
  | `(tactic| projectGuard [$xs,*] from $h) => `(tactic| simpa [$xs,*] using $h)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.conditions rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.body rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.result rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have nz : env "e" ≠ 0 := by
    have tmp := guards (rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Condition.Holds,Defined,eval,i2,im] from tmp
  constructor
  · intro j mem
    esimp [rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,im,i2,i3,i4] at h ⊢
    all_goals tauto
  · intro Φ slopes
    have h1 := slopes (rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,im,i2,i3,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,im,i2,i3,i4,assignmentWithIntegralValues,nz]
    · have h := (h1.const_mul ((((env "d")^2)*(((env "e")^2)⁻¹)))).add (h2.const_mul (((-1):K)*((1:K)*(((env "e")^2)⁻¹))))
      have hs := source.self_of_nhds
      esimp [rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,im,i2,i3,i4] at hs
      convert h using 1
      · funext z
        esimp [rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,im,i2,i3,i4,assignmentWithIntegralValues]
      · esimp [rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,im,i2,i3,i4]
        obtain ⟨_,hb,hr⟩ := hs
        generalize eR : I.root (env "a"+env "b"*t^2+env "c"*t^4) 2 = R at hr ⊢
        generalize eB : env "d"+env "e"*t^2 = B at hb ⊢
        field_simp [hb,hr,nz]
        subst B
        ring

theorem rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.Holds .real := rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_of_laws_integer_exponents _

theorem rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.Holds .complex := rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_of_laws_integer_exponents _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_four
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_three
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero
attribute [local simp] _root_.OSR.Toolkit.intValue_real_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_three
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four
attribute [local simp] _root_.OSR.Toolkit.intValue_real_five
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two_add_neg_one _root_.OSR.Toolkit.intValue_real_four_add_neg_one

set_option maxHeartbeats 1800000 in
set_option maxHeartbeats 1800000 in
end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.2.4 #83 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_not_holds_real : ¬rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real := by
  show ¬rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion h (by simp [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.2.2.4 #81 fails over `ℝ` at `a = 0`, `m = 4`, `p = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_not_holds_real : ¬rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion h (by simp [rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" then 4 else if s = "p" then -2 else 1)
    (by real_defined [rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #86: splitting into two integrals. -/
theorem rubi01_02_02_04Rule086XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule086XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.conditions
      rubi01_02_02_04Rule086XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.body rubi01_02_02_04Rule086XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.result
      rubi01_02_02_04Rule086XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule086XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hk1 := hcs
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬e = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + c * x ^ 4) 2 = 0 ∨ P.powDefined (I.root (a + c * x ^ 4) 2)
    (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi01_02_02_04Rule086XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real : rubi01_02_02_04Rule086XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule086XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi01_02_02_04Rule086XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex : rubi01_02_02_04Rule086XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule086XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1224c78` with the condition `d ≠ 0`. -/
def rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion with
    id := rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.gt (.var "p") (.int 0),
    .gt (.int (-2)) (.var "m")] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #78: splitting into two integrals. -/
theorem rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord2.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 4) :=
    hba.mono fun x h => K.defined_of_eq_add_int (4) h (by push_cast; ring)
  have hg1 : ¬d ^ 2 = 0 := by grind
  have hg2 : ¬(f) ^ 4 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 4) = P.pow (f * t) m * (f * t) ^ 4 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 4 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 4) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_two_lt_or_lt_neg_two

theorem rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_two_lt_or_lt_neg_two

end

section
open OSR OSR.Calculus

/-- `r1224c79` with the conditions `d ≠ 0` and `e ≠ 0`. -/
def rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with
    id := rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.var "p") (.int 0),
    .gt (.int 0) (.var "m")] ++ [.ne (.var "d") (.int 0), .ne (.var
      "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #79: splitting into two integrals. -/
theorem rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, ho1, ho2, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 2) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1224c80` with the conditions `d ≠ 0` and `e ≠ 0`. -/
def rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion with
    id := rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.gt (.var "p") (.int 0),
    .gt (.int 0) (.var "m")] ++ [.ne (.var "d") (.int 0), .ne (.var
      "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #80: splitting into two integrals. -/
theorem rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, ho2, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 2) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1224c83` with the condition `c d^2 + a e^2 - b d e ≠ 0`. -/
def rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionCopy with
    id := "integration.rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate"
    conditions := rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionCopy.conditions ++ [.ne (.app2 .add (.app2 .add (.app2
      .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul
      (.var "b") (.var "d")) (.var "e")))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))
      (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #83: splitting into two integrals. -/
theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hl1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + (-2)) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz3
  grind

theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1224c81` with the condition `c d^2 + a e^2 - b d e ≠ 0`. -/
def rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with
    id := rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 2)] ++ [.ne (.app2 .add (.app2 .add (.app2
      .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul
      (.var "b") (.var "d")) (.var "e")))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))
      (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #81: splitting into two integrals. -/
theorem rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hl1, hl2, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord2.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + (-4)) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz3
  grind

theorem rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.real_linear_ne_zero_of_two_lt_or_lt_neg_two

theorem rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_04Rule081XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.complex_linear_ne_zero_of_two_lt_or_lt_neg_two

end

section
open OSR OSR.Calculus

/-- `r1224c82` with the condition `c d^2 + a e^2 ≠ 0`. -/
def rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion with
    id := rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 2)] ++ [.ne (.app2 .add (.app2 .mul (.var
      "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int
      0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #82: splitting into two integrals. -/
theorem rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hl2, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord2.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (f * t) (m + (-4)) = W2 at *
  generalize P.pow (a + c * t ^ 4) p = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.real_linear_ne_zero_of_two_lt_or_lt_neg_two

theorem rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.complex_linear_ne_zero_of_two_lt_or_lt_neg_two

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.conditions rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.body rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.result rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  have h1 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have ha : a ≠ 0 := by tauto
  have hk : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  obtain ⟨hD, hs⟩ : d + e * x ^ 2 ≠ 0 ∧ I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [← mul_ne_zero_iff]; tauto
  have hDs := mul_ne_zero hD hs
  refine ⟨by tauto, by tauto, ?_⟩
  have hs1 := L.root_sq _ h1
  clear hc hv hF h1
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  clear hs1
  have hk1 : a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) ≠ 0 := fun h => hk (by linear_combination h)
  have hk2 := right_ne_zero_of_mul hk1
  have hk3 : a * q ^ 2 * d ^ 2 + -1 * a * e ^ 2 = a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) := by ring
  rw [hk3]
  clear hk hk1 hk3 hDs
  generalize I.root (a + a * q ^ 2 * x ^ 4) 2 = s at *
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : q ^ 2 * d ^ 2 + -1 * e ^ 2 = N at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.body rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.result rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  have h1 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have ha : a ≠ 0 := by tauto
  have hk : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  obtain ⟨hD, hs⟩ : d + e * x ^ 2 ≠ 0 ∧ I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [← mul_ne_zero_iff]; tauto
  have hDs := mul_ne_zero hD hs
  refine ⟨by tauto, by tauto, ?_⟩
  have hs1 := L.root_sq _ h1
  clear hc hv hF h1
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  clear hs1
  have hk1 : a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) ≠ 0 := fun h => hk (by linear_combination h)
  have hk2 := right_ne_zero_of_mul hk1
  have hk3 : a * q ^ 2 * d ^ 2 + -1 * a * e ^ 2 = a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) := by ring
  rw [hk3]
  clear hk hk1 hk3 hDs
  generalize I.root (a + b * x ^ 2 + a * q ^ 2 * x ^ 4) 2 = s at *
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : q ^ 2 * d ^ 2 + -1 * e ^ 2 = N at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.heads rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.heads rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_02_04Rule092XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule092XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.conditions rubi01_02_02_04Rule092XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.body rubi01_02_02_04Rule092XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.result rubi01_02_02_04Rule092XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule092XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨⟨⟨ha, h1⟩, h⟩, -, hr⟩ := hc
  obtain ⟨hW, hF⟩ := hF
  have e1 := L.root_sq _ h1
  obtain ⟨hD, hW0⟩ := mul_ne_zero_iff.1 hF
  clear hF
  generalize I.root (a + c * x ^ 4) 2 = W at *
  generalize I.root (c * a⁻¹) 2 = r at *
  have hc1 : c = a * r ^ 2 := by rw [e1]; field_simp
  have he : e = 2 * r * d := by
    have h2 : a * r * (e - 2 * r * d) = 0 := by linear_combination -h + 2 * d * hc1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (mul_ne_zero ha hr))
  subst he
  have hd : d ≠ 0 := fun h0 => hD (by rw [h0]; ring)
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have k0 : 2 * r * d ≠ 0 := mul_ne_zero (mul_ne_zero h2 hr) hd
  have ed : 2 * r * d + -1 * d * r = r * d := by ring
  refine ⟨⟨⟨⟨ha, h1⟩, hW, hW0⟩, ⟨ha, h1⟩, hW, mul_ne_zero hD hW0⟩,
    ⟨⟨⟨ha, h1⟩, mul_ne_zero k0 hr⟩, ⟨ha, h1⟩, ?_⟩, ?_⟩
  · rw [ed]; exact mul_ne_zero k0 (mul_ne_zero hr hd)
  have ex : d + 2 * r * d * x ^ 2 = d * (1 + 2 * r * x ^ 2) := by ring
  have hx : 1 + 2 * r * x ^ 2 ≠ 0 := right_ne_zero_of_mul (ex ▸ hD)
  rw [ed, ex]
  field_simp
  ring

theorem rubi01_02_02_04Rule092XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real : rubi01_02_02_04Rule092XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_04Rule092XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule092XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex : rubi01_02_02_04Rule092XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .complex := rubi01_02_02_04Rule092XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_04Rule091XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule091XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_04Rule091XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.body rubi01_02_02_04Rule091XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.result rubi01_02_02_04Rule091XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule091XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨⟨ha, h1⟩, h⟩, -, hr⟩ := hc
  obtain ⟨hW, hF⟩ := hF
  have e1 := L.root_sq _ h1
  obtain ⟨hD, hW0⟩ := mul_ne_zero_iff.1 hF
  clear hF
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = W at *
  generalize I.root (c * a⁻¹) 2 = r at *
  have hc1 : c = a * r ^ 2 := by rw [e1]; field_simp
  have he : e = 2 * r * d := by
    have h2 : a * r * (e - 2 * r * d) = 0 := by linear_combination -h + 2 * d * hc1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (mul_ne_zero ha hr))
  subst he
  have hd : d ≠ 0 := fun h0 => hD (by rw [h0]; ring)
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have k0 : 2 * r * d ≠ 0 := mul_ne_zero (mul_ne_zero h2 hr) hd
  have ed : 2 * r * d + -1 * d * r = r * d := by ring
  refine ⟨⟨⟨⟨ha, h1⟩, hW, hW0⟩, ⟨ha, h1⟩, hW, mul_ne_zero hD hW0⟩,
    ⟨⟨⟨ha, h1⟩, mul_ne_zero k0 hr⟩, ⟨ha, h1⟩, ?_⟩, ?_⟩
  · rw [ed]; exact mul_ne_zero k0 (mul_ne_zero hr hd)
  have ex : d + 2 * r * d * x ^ 2 = d * (1 + 2 * r * x ^ 2) := by ring
  have hx : 1 + 2 * r * x ^ 2 ≠ 0 := right_ne_zero_of_mul (ex ▸ hD)
  rw [ed, ex]
  field_simp
  ring

theorem rubi01_02_02_04Rule091XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_04Rule091XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_04Rule091XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule091XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex : rubi01_02_02_04Rule091XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex := rubi01_02_02_04Rule091XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.conditions rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.body rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.result rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, ⟨k1, hi1⟩, Ho1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨H8, H9, H10⟩ := hF
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (2 * k1 - 5) = (x ^ k1) ^ 2
      * (x ^ 5)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 (-5) (by ring)
          (by simp only [zpow_neg, zpow_ofNat])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 5) (r := (x ^ k1) ^ 2 * (x ^ 5)⁻¹) (2
      * k1 - 5) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 6) = (x ^ k1) ^ 2
      * (x ^ 6)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 (-6) (by ring)
          (by simp only [zpow_neg, zpow_ofNat])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 5 + -1) (r := (x ^ k1) ^ 2
      * (x ^ 6)⁻¹) (2 * k1 - 6) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz3)
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 6) (r := (x ^ k1) ^ 2 * (x ^ 6)⁻¹) (2
      * k1 - 6) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : 2 * (k1 : 𝕜) - 3 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : c * e * (2 * (k1 : 𝕜) + -1 * 3) ≠ 0 := by
    rw [show c * e * (2 * (k1 : 𝕜) + -1 * 3) = c * e * (2 * (k1 : 𝕜) - 3) by ring]
    exact mul_ne_zero (mul_ne_zero (H7) (H4)) (hn1)
  have hn3 : I.root (a + b * x ^ 2 + c
      * x ^ 4) 2 ≠ 0 := fun h => H10 (by linear_combination (d + e * x ^ 2) * h)
  have hn4 := L.ne_zero_of_root_ne_zero H9 hn3
  have hn5 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := fun h => hn4 (by linear_combination h)
  refine ⟨⟨hp4.1, H9, H10⟩, ⟨⟨⟨⟨hp2.1, H9⟩, hn2⟩, hn2⟩, fun _ => hn5⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : 2 * (k1 : 𝕜) + -1 * 3 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : d + e * x ^ 2 ≠ 0 := fun h => H10
      (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn8 : d + e * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  have hs1 := L.root_sq _ H9
  generalize x ^ k1 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : 2 * (k1 : 𝕜) + -1 * 3 = D2 at *
  generalize eD3 : d + e * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_real : rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.HoldsForAllExponents .real := rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_complex : rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.HoldsForAllExponents .complex := rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.conditions rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.body rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.result rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨H6, H7, H8⟩ := hF
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (2 * k1 - 5) = (x ^ k1) ^ 2
      * (x ^ 5)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 2 (-5) (by ring)
          (by simp only [zpow_neg, zpow_ofNat])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 5) (r := (x ^ k1) ^ 2 * (x ^ 5)⁻¹) (2
      * k1 - 5) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 6) = (x ^ k1) ^ 2
      * (x ^ 6)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 2 (-6) (by ring)
          (by simp only [zpow_neg, zpow_ofNat])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 5 + -1) (r := (x ^ k1) ^ 2
      * (x ^ 6)⁻¹) (2 * k1 - 6) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz3)
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 6) (r := (x ^ k1) ^ 2 * (x ^ 6)⁻¹) (2
      * k1 - 6) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : 2 * (k1 : 𝕜) - 3 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : c * e * (2 * (k1 : 𝕜) + -1 * 3) ≠ 0 := by
    rw [show c * e * (2 * (k1 : 𝕜) + -1 * 3) = c * e * (2 * (k1 : 𝕜) - 3) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H3)) (hn1)
  have hn3 : I.root (a + c * x ^ 4) 2 ≠ 0 := fun h => H8 (by linear_combination (d + e * x ^ 2) * h)
  have hn4 := L.ne_zero_of_root_ne_zero H7 hn3
  have hn5 : a + c * x ^ 4 ≠ 0 := fun h => hn4 (by linear_combination h)
  refine ⟨⟨hp4.1, H7, H8⟩, ⟨⟨⟨⟨hp2.1, H7⟩, hn2⟩, hn2⟩, fun _ => hn5⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn6 : 2 * (k1 : 𝕜) + -1 * 3 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : d + e * x ^ 2 ≠ 0 := fun h => H8 (by linear_combination I.root (a + c * x ^ 4) 2 * h)
  have hn8 : d + e * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  have hs1 := L.root_sq _ H7
  generalize x ^ k1 = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D1 at *
  generalize eD2 : 2 * (k1 : 𝕜) + -1 * 3 = D2 at *
  generalize eD3 : d + e * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_real : rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.HoldsForAllExponents .real := rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_complex : rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.HoldsForAllExponents .complex := rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl [(.ne (.pow (.var "d") (.int 2)) (.int 0)), (.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int 0))]
    (by simp [rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real_integer_exponents : rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl [(.ne (.pow (.var "d") (.int 2)) (.int 0)), (.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int 0))]
    (by simp [rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule080XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex_integer_exponents : rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real_integer_exponents : rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex_integer_exponents : rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real_integer_exponents : rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex_integer_exponents : rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real_integer_exponents : rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex_integer_exponents : rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real_integer_exponents : rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Integrate the release rule as printed under its source conditions., with c d^2 + a e^2 ≠ 0. -/
def rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:84"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int (2))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.int (2)))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int (2)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (-1)))))]
  conditions := [.gt (.int (-1)) (.var "p"), .gt (.var "m") (.int (0)),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  independent := ["a", "c", "d", "e", "f", "m", "p"]
  priority := 1690
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#84", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨-, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + -1 * 2) (r := P.pow (f * x) m * ((f * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + c * x ^ 4) (e := p + 1) (r := P.pow (a + c * x ^ 4) p * (a + c * x ^ 4)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨hp1.1, H8⟩, ⟨hp1.1, hp2.1⟩, H9⟩, ⟨H6, H6⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination f * h)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow (a + c * x ^ 4) p = X2 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule085XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule085XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_04Rule085XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.body rubi01_02_02_04Rule085XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.result rubi01_02_02_04Rule085XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule085XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  have h2e : 2 * e ≠ 0 := mul_ne_zero two_ne_zero hc
  refine ⟨⟨⟨h1, hs⟩, h1, h2⟩, ⟨h2e, h2e⟩, ?_⟩
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = s at *
  field_simp
  ring

theorem rubi01_02_02_04Rule085XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_04Rule085XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_04Rule085XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule085XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex : rubi01_02_02_04Rule085XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex := rubi01_02_02_04Rule085XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule093XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule093XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_04Rule093XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.body rubi01_02_02_04Rule093XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.result rubi01_02_02_04Rule093XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule093XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨he, ⟨⟨ha, h1⟩, hN⟩, -, hq0⟩ := hc
  obtain ⟨hT, hF⟩ := hF
  obtain ⟨hD, hs⟩ := mul_ne_zero_iff.1 hF
  have hk0 : c ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 2 hq0 (by rw [L.root_sq _ h1, zero_mul])
  have hk1 := mul_ne_zero (mul_ne_zero hk0 he) hN
  have hk2 := mul_ne_zero he hN
  have hk3 := mul_ne_zero he hq0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hk1 hk2 hk3 hF hk0
  have hs1 := L.root_sq _ h1
  generalize hqv : I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  have hT0 := hT
  clear hT hT0
  generalize I.root (a + b * x ^ 2 + a * q ^ 2 * x ^ 4) 2 = s at *
  clear hs1 h1 hqv
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : e + -1 * d * q = N at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_02_04Rule093XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_04Rule093XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_04Rule093XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule093XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex : rubi01_02_02_04Rule093XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex := rubi01_02_02_04Rule093XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule094XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule094XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.conditions rubi01_02_02_04Rule094XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.body rubi01_02_02_04Rule094XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.result rubi01_02_02_04Rule094XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule094XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨he, ⟨⟨ha, h1⟩, hN⟩, -, hq0⟩ := hc
  obtain ⟨hT, hF⟩ := hF
  obtain ⟨hD, hs⟩ := mul_ne_zero_iff.1 hF
  have hk0 : c ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 2 hq0 (by rw [L.root_sq _ h1, zero_mul])
  have hk1 := mul_ne_zero (mul_ne_zero hk0 he) hN
  have hk2 := mul_ne_zero he hN
  have hk3 := mul_ne_zero he hq0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hk1 hk2 hk3 hF hk0
  have hs1 := L.root_sq _ h1
  generalize hqv : I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  have hT0 := hT
  clear hT hT0
  generalize I.root (a + a * q ^ 2 * x ^ 4) 2 = s at *
  clear hs1 h1 hqv
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : e + -1 * d * q = N at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_02_04Rule094XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real : rubi01_02_02_04Rule094XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_04Rule094XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule094XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex : rubi01_02_02_04Rule094XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .complex := rubi01_02_02_04Rule094XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
