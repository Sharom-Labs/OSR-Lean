module

public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules001To040
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate : CalculusRule := {rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion with
  id := rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion.id ++ "Nondegenerate", conditions := [] ++ [Toolkit.bTimesCMinusATimesDNonzeroCondition]}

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

theorem rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate.conditions rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate.body rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate.result rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : ((env "b"*env "c")+(((-1):K)*env "a"*env "d"))≠0 := by
    have h := guards (rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    simpa [rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate,rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion,Condition.Holds,Defined,eval,i2] using h
  try simp at guard
  constructor
  · intro i mem
    simplifyExpr [rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate,rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate,rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate,rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate,rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2,assignmentWithIntegralValues,guard]
    · have h := ((h1.const_mul ((((env "b"*env "e")+(((-1):K)*env "a"*env "f"))*(((env "b"*env "c")+(((-1):K)*env "a"*env "d"))⁻¹)))).add (h2.const_mul (((-1):K)*(((env "d"*env "e")+(((-1):K)*env "c"*env "f"))*(((env "b"*env "c")+(((-1):K)*env "a"*env "d"))⁻¹)))))
      have source0 := source.self_of_nhds
      simplifyExpr [rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate,rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2] at source0
      obtain ⟨ha,hb⟩ := source0
      convert h using 1
      · funext z
        simplifyExpr [rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate,rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2,assignmentWithIntegralValues]
      · simplifyExpr [rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate,rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2]
        generalize eqA : env "a" + env "b"*t^2 = A at ha ⊢
        generalize eqB : env "c" + env "d"*t^2 = B at hb ⊢
        generalize eqD : env "b"*env "c"+ -(env "a"*env "d") = D at guard ⊢
        field_simp [ha,hb,guard]
        subst A B D
        ring

theorem rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate.Holds .real := rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate_holds_of_laws_integer_exponents _

theorem rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate.Holds .complex := rubi01_01_02_05Rule002QuadraticBinomialOverTwoQuadraticBinomialsExpansionNondegenerate_holds_of_laws_integer_exponents _

end

section
open OSR OSR.Calculus

def rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate : CalculusRule := {rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion with
  id := rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion.id ++ "Nondegenerate", conditions := [] ++ [.ne (.var "d") (.int 0)]}

def rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate : CalculusRule := {rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion with
  id := rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion.id ++ "Nondegenerate", conditions := [] ++ [.ne (.var "b") (.int 0)]}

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

theorem rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_holds_of_laws_integer_exponents  (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.conditions rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.body rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.result rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  constructor
  · intro j mem
    simplifyExpr [rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i4,assignmentWithIntegralValues]
    · have h := (h1.const_mul ((env "e"))).add (h2.const_mul ((env "f")))
      have hs := source.self_of_nhds
      simplifyExpr [rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i4,assignmentWithIntegralValues]
      · simplifyExpr [rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i4]
        ring

theorem rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_holds_real_integer_exponents : rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.Holds .real := rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_holds_of_laws_integer_exponents _

theorem rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.Holds .complex := rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_holds_of_laws_integer_exponents _

theorem rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents  (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate.body rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : (env "d") ≠ 0 := by
    have H := guards (rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    simpa [rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate,rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion,Condition.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate,rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate,rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate,rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate,rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion,Defined,eval,im,i2,i4,assignmentWithIntegralValues,guard]
    · have h := (h1.const_mul (((env "f")*((env "d")⁻¹)))).add (h2.const_mul (((((env "d")*(env "e"))+((-1:K)*(env "c")*(env "f")))*((env "d")⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate,rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate,rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion,Defined,eval,im,i2,i4,assignmentWithIntegralValues]
      · simplifyExpr [rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate,rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion,Defined,eval,im,i2,i4]
        obtain ⟨_,hb⟩ := hs
        generalize eB : env "c" + env "d"*t^2 = B at hb ⊢
        field_simp [hb,guard]
        subst B
        ring

theorem rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate.Holds .real := rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents _

theorem rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate.Holds .complex := rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents _

theorem rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents  (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.body rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : (env "b") ≠ 0 := by
    have H := guards (rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    simpa [rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion,Condition.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i4,assignmentWithIntegralValues,guard]
    · have h := (h1.const_mul (((env "f")*((env "b")⁻¹)))).add (h2.const_mul (((((env "b")*(env "e"))+((-1:K)*(env "a")*(env "f")))*((env "b")⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i4,assignmentWithIntegralValues]
      · simplifyExpr [rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i4]
        obtain ⟨_,hb,hr⟩ := hs
        generalize eR : I.root (env "c" + env "d"*t^2) 2 = R at hr ⊢
        generalize eB : env "a" + env "b"*t^2 = B at hb ⊢
        field_simp [hb,hr,guard]
        subst B
        ring

theorem rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.Holds .real := rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents _

theorem rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.Holds .complex := rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents _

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05 with non-degeneracy conditions (numerically checked) -/
def rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 9502
  description := "RUBI 1.1.3.5 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:12" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#12"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_complex_integer_exponents : rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.conditions rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.body rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.result rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.integrals
  have hm1 : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-1)
  have hm2 : FieldInterpretation.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-2)
  have h2 : FieldInterpretation.complex.toInt? (2 : ℂ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 2
  have hm11 : FieldInterpretation.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.complex.toInt? (1 : ℂ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 1
  have hn3 : FieldInterpretation.complex.toInt? (3 : ℂ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 3
  have hn21 : FieldInterpretation.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 0
  have hn4 : FieldInterpretation.complex.toInt? (4 : ℂ) = some 4 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 4
  have hn5 : FieldInterpretation.complex.toInt? (5 : ℂ) = some 5 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 5
  have hn6 : FieldInterpretation.complex.toInt? (6 : ℂ) = some 6 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 6
  have hn7 : FieldInterpretation.complex.toInt? (7 : ℂ) = some 7 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 7
  have hn8 : FieldInterpretation.complex.toInt? (8 : ℂ) = some 8 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 8
  have hmm3 : FieldInterpretation.complex.toInt? (-3 : ℂ) = some (-3) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-3)
  have hmm4 : FieldInterpretation.complex.toInt? (-4 : ℂ) = some (-4) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-4)
  have hmm5 : FieldInterpretation.complex.toInt? (-5 : ℂ) = some (-5) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-5)
  have hmm6 : FieldInterpretation.complex.toInt? (-6 : ℂ) = some (-6) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-6)
  have dln : ∀ z : ℂ, FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, FieldInterpretation.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dsec : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, FieldInterpretation.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, FieldInterpretation.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, FieldInterpretation.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, FieldInterpretation.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, FieldInterpretation.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, FieldInterpretation.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, FieldInterpretation.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, FieldInterpretation.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, FieldInterpretation.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, FieldInterpretation.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, FieldInterpretation.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, FieldInterpretation.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, FieldInterpretation.complex.root z n = ComplexFunctions.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, FieldInterpretation.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, ComplexFunctions.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, ComplexFunctions.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, ComplexFunctions.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [ComplexFunctions.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.complex _ ((rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.integrals[0]!).2) ((rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.integrals[1]!).2) (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hsl0 : eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) ∈ Complex.slitPlane := by
    refine Toolkit.slitPlane_of_eventually_defined (u := fun v => eval FieldInterpretation.complex (Function.update env "x" v) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (hasStrictDerivAt_eval DerivativeLaws.complex "x" env t (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (by first | (simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast]; done) | (simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))))
  have hsn0 : ComplexFunctions.sqrt (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hsl0 hnz0
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hsq0 hsn0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, eval, derivativeExpr, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       first | grind | (try ring_nf at *); grind)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion with non-degeneracy conditions (numerically checked) -/
def rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 9503
  description := "RUBI 1.1.3.5 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:13" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#13"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.body rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.integrals
  have hm1 : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-1)
  have hm2 : FieldInterpretation.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-2)
  have h2 : FieldInterpretation.complex.toInt? (2 : ℂ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 2
  have hm11 : FieldInterpretation.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.complex.toInt? (1 : ℂ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 1
  have hn3 : FieldInterpretation.complex.toInt? (3 : ℂ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 3
  have hn21 : FieldInterpretation.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 0
  have hn4 : FieldInterpretation.complex.toInt? (4 : ℂ) = some 4 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 4
  have hn5 : FieldInterpretation.complex.toInt? (5 : ℂ) = some 5 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 5
  have hn6 : FieldInterpretation.complex.toInt? (6 : ℂ) = some 6 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 6
  have hn7 : FieldInterpretation.complex.toInt? (7 : ℂ) = some 7 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 7
  have hn8 : FieldInterpretation.complex.toInt? (8 : ℂ) = some 8 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 8
  have hmm3 : FieldInterpretation.complex.toInt? (-3 : ℂ) = some (-3) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-3)
  have hmm4 : FieldInterpretation.complex.toInt? (-4 : ℂ) = some (-4) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-4)
  have hmm5 : FieldInterpretation.complex.toInt? (-5 : ℂ) = some (-5) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-5)
  have hmm6 : FieldInterpretation.complex.toInt? (-6 : ℂ) = some (-6) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-6)
  have dln : ∀ z : ℂ, FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, FieldInterpretation.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dsec : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, FieldInterpretation.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, FieldInterpretation.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, FieldInterpretation.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, FieldInterpretation.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, FieldInterpretation.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, FieldInterpretation.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, FieldInterpretation.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, FieldInterpretation.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, FieldInterpretation.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, FieldInterpretation.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, FieldInterpretation.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, FieldInterpretation.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, FieldInterpretation.complex.root z n = ComplexFunctions.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, FieldInterpretation.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, ComplexFunctions.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, ComplexFunctions.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, ComplexFunctions.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [ComplexFunctions.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.complex _ ((rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.integrals[0]!).2) ((rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.var "c") (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hsl0 : eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) ∈ Complex.slitPlane := by
    refine Toolkit.slitPlane_of_eventually_defined (u := fun v => eval FieldInterpretation.complex (Function.update env "x" v) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (hasStrictDerivAt_eval DerivativeLaws.complex "x" env t (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (by first | (simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast]; done) | (simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))))
  have hsn0 : ComplexFunctions.sqrt (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hsl0 hnz0
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hsq0 hsn0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, eval, derivativeExpr, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       first | grind | (try ring_nf at *); grind)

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

/-- rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion with NeQ[b, 0] (numerically checked) -/
def rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "r", "q"]
  conditions := [.gt (.var "q") (.int 1),
    .ne (.var "b") (.int 0)]
  priority := 9080
  description := "rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion with NeQ[b, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:25" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#25"

/-- rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05 with NeQ[Power[Add[Multiply[b, c], Multiply[-1, a, d]], 2], 0] (numerically checked) -/
def rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 2))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int 2))) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int 2))) (.var "f"))) (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "q", "r"]
  conditions := [.gt (.int (-1)) (.var "q"),
    .gt (.var "r") (.int 1),
    .ne (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int 0)]
  priority := 9109
  description := "rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05 with NeQ[Power[Add[Multiply[b, c], Multiply[-1, a, d]], 2], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:24" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#24"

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

theorem rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_real_integer_exponents : rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.conditions rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.body
    rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.result rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    intro h'; apply h; linear_combination h'
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.body →
      0 < env "e" + env "f" * w ^ 2 ∧ env "a" + env "b" * w ^ 2 ≠ 0 ∧ env "c" + env "d" *
          w ^ 2 ≠ 0 := by
    intro w h
    simp [rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    have hs : Real.sqrt (env "e" + env "f" * w ^ 2) ≠ 0 := by tauto
    refine ⟨Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)), ?_, ?_⟩ <;> tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      have hs := (Real.sqrt_pos.mpr h.1).ne'
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, h.1.le, hs] at h ⊢
      try tauto
  · filter_upwards with w
    simp [rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at *
    try tauto
  · simp only [rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.result) = fun w => env "b" *
            (env "b" * env "c" + -(env "a" * env "d"))⁻¹ * Φ "I1" w + -(env "d") *
            (env "b" * env "c" + -(env "a" * env "d"))⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    have h0 := hD t hF.self_of_nhds
    simp [rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] at h0 ⊢
    obtain ⟨hE0, hA0, hC0⟩ := h0
    have hS0 : Real.sqrt (env "e" + env "f" * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hE0).ne'
    have hW' : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by
      intro h; apply hW; linear_combination h
    generalize Real.sqrt (env "e" + env "f" * t ^ 2) = S at hS0 ⊢
    field_simp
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
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.body rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.integrals
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2
  have hm11 : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.real.toInt? (1 : ℝ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 1
  have hn3 : FieldInterpretation.real.toInt? (3 : ℝ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 3
  have hn21 : FieldInterpretation.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 0
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, FieldInterpretation.real.root z n = Real.sqrt z := fun _ _ => rfl
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.integrals[0]!).2) ((rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [droot, Real.sqrt_eq_zero', rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, hm1, h2] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)) (by simp [rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.var "c") (.int 0)) (by simp [rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc1]
  · simp [Defined, eval, hm1, hc1]
  · simp [DerivativeLaws.real, droot, Real.sqrt_eq_zero', rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, Real.sqrt_eq_zero', rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, hm1, h2]
    simp_all
  · simp [DerivativeLaws.real, droot, Real.sqrt_eq_zero', rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, Real.sqrt_eq_zero', rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, hm1, h2]
    simp_all
  · simp [droot, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, eval, hm1, h2]
    field_simp
    grind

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

/-- **1.1.3.5 #25** with `b ≠ 0` and `q > 1`: `d (a + b x²) + (b c - a d) = b (c + d x²)`. -/
theorem rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.body rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hg_q := hc (.gt (.var "q") (.int 1)) (by simp [rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate])
  rcases hk_q : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_q] at h
  have h_q : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  rcases hk_r : I.toInt? (env "r") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_q, hk_r] at h
  have h_r : env "r" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_r
  have hk1 : 1 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_q
    rw [h_q] at hg_q
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_q
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "q" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have e1' : I.toInt? (env "q" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.body →
      (k < 0 → (env "c" + env "d" * w ^ 2) ≠ 0) ∧ (l < 0 → (env "e" + env "f" * w ^ 2) ≠ 0) ∧ (env "a" + env "b" * w ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hk_q, hk_r, Toolkit.toInt_two, Toolkit.toInt_neg_one] at h
    refine ⟨?_, ?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hw' := hD w hw
      simp [Defined, eval, hk_q, hk_r, e1, e1', Toolkit.toInt_two, Toolkit.toInt_neg_one, hw'.2.2]
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> first | exact absurd h (by omega) | exact hw'.1 (by omega) | exact hw'.2.1 (by omega)
    · filter_upwards [hF] with w hw
      have hw' := hD w hw
      simp [Defined, eval, hk_q, hk_r, e1, e1', Toolkit.toInt_two, Toolkit.toInt_neg_one, hw'.2.2]
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> first | exact absurd h (by omega) | exact hw'.1 (by omega) | exact hw'.2.1 (by omega)
  · exact Eventually.of_forall fun w => by
      simp [rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | exact hb0 | (intro h; apply hW; linear_combination (env "b" * env "c" + -1 * env "a" * env "d") * h)
  · simp only [rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t ^ 2) ^ (k - 1) * (env "e" + env "f" * t ^ 2) ^ l) t := by
      convert hΦ1 using 1
      simp [eval, hk_q, hk_r, e1, e1', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    have hΦ2' : HasDerivAt (Φ "I2") ((env "c" + env "d" * t ^ 2) ^ (k - 1) * (env "e" + env "f" * t ^ 2) ^ l * (env "a" + env "b" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_q, hk_r, e1, e1', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    have hEF : eval I (Function.update env "x" t) rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.body = (env "c" + env "d" * t ^ 2) ^ k * (env "e" + env "f" * t ^ 2) ^ l * (env "a" + env "b" * t ^ 2)⁻¹ := by
      simp [rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, eval, hk_q, hk_r, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.result) =
        fun w => env "d" * (env "b")⁻¹ * Φ "I1" w + (env "b" * env "c" + -1 * env "a" * env "d") * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hZ : (env "c" + env "d" * t ^ 2) ^ k = (env "c" + env "d" * t ^ 2) ^ (k - 1) * (env "c" + env "d" * t ^ 2) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hZ]
    have hA : (env "a" + env "b" * t ^ 2) * (env "a" + env "b" * t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ ht.2.2
    have hb : env "b" * (env "b")⁻¹ = 1 := mul_inv_cancel₀ hb0
    generalize (env "c" + env "d" * t ^ 2) ^ (k - 1) = Z
    generalize (env "e" + env "f" * t ^ 2) ^ l = Y
    generalize (env "a" + env "b" * t ^ 2)⁻¹ = Ai at hA ⊢
    generalize (env "b")⁻¹ = bi at hb ⊢
    linear_combination (Z * Y) * ((Ai * (env "c" + env "d" * t ^ 2)) * hb + (-(env "d" * bi)) * hA)

theorem rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.Holds .real :=
  rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.Holds .complex :=
  rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

/-- **1.1.3.5 #24** with `(b c - a d)² ≠ 0`, `q < -1` and `r > 1`: `b (b e - a f) (c + d x²)² - (a + b x²) K(x) = (b c - a d)² (e + f x²)`. -/
theorem rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.conditions rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.body rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.result rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "b" * env "c" + -1 * env "a" * env "d") ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int 0)) (by simp [rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hg_q := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate])
  have hg_r := hc (.gt (.var "r") (.int 1)) (by simp [rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate])
  rcases hk_q : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, hk_q] at h
  have h_q : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  rcases hk_r : I.toInt? (env "r") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, hk_q, hk_r] at h
  have h_r : env "r" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_r
  have hk1 : k < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_q
    rw [h_q] at hg_q
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_q
    exact_mod_cast (hlt _ _).1 h'
  have hl1 : 1 < l := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_r
    rw [h_r] at hg_r
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((l : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_r
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "q" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have e2 : I.toInt? (env "r" + -1 * 1) = some (l - 1) := (I.toInt?_eq _ _).2 (by rw [h_r]; push_cast; ring)
  have e2' : I.toInt? (env "r" + -1) = some (l - 1) := (I.toInt?_eq _ _).2 (by rw [h_r]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.body →
      (k < 0 → (env "c" + env "d" * w ^ 2) ≠ 0) ∧ (l < 0 → (env "e" + env "f" * w ^ 2) ≠ 0) ∧ (env "a" + env "b" * w ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, hk_q, hk_r, Toolkit.toInt_two, Toolkit.toInt_neg_one] at h
    refine ⟨?_, ?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hw' := hD w hw
      simp [Defined, eval, hk_q, hk_r, e1, e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one, hw'.2.2]
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> first | exact absurd h (by omega) | exact hw'.1 (by omega) | exact hw'.2.1 (by omega)
    · filter_upwards [hF] with w hw
      have hw' := hD w hw
      simp [Defined, eval, hk_q, hk_r, e1, e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one, hw'.2.2]
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> first | exact absurd h (by omega) | exact hw'.1 (by omega) | exact hw'.2.1 (by omega)
  · exact Eventually.of_forall fun w => by
      simp [rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | exact hb0 | (intro h; apply hW; linear_combination (env "b" * env "c" + -1 * env "a" * env "d") * h)
  · simp only [rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t ^ 2) ^ (k + 2) * (env "e" + env "f" * t ^ 2) ^ (l - 1) * (env "a" + env "b" * t ^ 2)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, hk_q, hk_r, e1, e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    have hΦ2' : HasDerivAt (Φ "I2") ((env "c" + env "d" * t ^ 2) ^ k * (env "e" + env "f" * t ^ 2) ^ (l - 1) * (2 * env "b" * env "c" * env "d" * env "e" + -1 * env "a" * env "d" ^ 2 * env "e" + -1 * env "b" * env "c" ^ 2 * env "f" + env "d" ^ 2 * (env "b" * env "e" + -1 * env "a" * env "f") * t ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, hk_q, hk_r, e1, e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    have hEF : eval I (Function.update env "x" t) rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.body = (env "c" + env "d" * t ^ 2) ^ k * (env "e" + env "f" * t ^ 2) ^ l * (env "a" + env "b" * t ^ 2)⁻¹ := by
      simp [rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, eval, hk_q, hk_r, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.result) =
        fun w => env "b" * (env "b" * env "e" + -1 * env "a" * env "f") * ((env "b" * env "c" + -1 * env "a" * env "d") ^ 2)⁻¹ * Φ "I1" w + -1 * 1 * ((env "b" * env "c" + -1 * env "a" * env "d") ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hC0 : (env "c" + env "d" * t ^ 2) ≠ 0 := ht.1 (by omega)
    have hZ : (env "c" + env "d" * t ^ 2) ^ (k + 2) = (env "c" + env "d" * t ^ 2) ^ k * (env "c" + env "d" * t ^ 2) ^ 2 := by
      rw [zpow_add₀ hC0]; norm_cast
    have hY : (env "e" + env "f" * t ^ 2) ^ l = (env "e" + env "f" * t ^ 2) ^ (l - 1) * (env "e" + env "f" * t ^ 2) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hZ, hY]
    have hA : (env "a" + env "b" * t ^ 2) * (env "a" + env "b" * t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ ht.2.2
    have hu : (env "b" * env "c" + -1 * env "a" * env "d") ^ 2 * ((env "b" * env "c" + -1 * env "a" * env "d") ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hW
    generalize (env "c" + env "d" * t ^ 2) ^ k = Z
    generalize (env "e" + env "f" * t ^ 2) ^ (l - 1) = Y
    generalize (env "a" + env "b" * t ^ 2)⁻¹ = Ai at hA ⊢
    generalize ((env "b" * env "c" + -1 * env "a" * env "d") ^ 2)⁻¹ = u at hu ⊢
    linear_combination (Z * Y) * ((Ai * (env "e" + env "f" * t ^ 2)) * hu + (u * (2 * env "b" * env "c" * env "d" * env "e" + -1 * env "a" * env "d" ^ 2 * env "e" + -1 * env "b" * env "c" ^ 2 * env "f" + env "d" ^ 2 * (env "b" * env "e" + -1 * env "a" * env "f") * t ^ 2)) * hA)

theorem rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_real_integer_exponents : rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.Holds .real :=
  rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_complex_integer_exponents : rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.Holds .complex :=
  rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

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

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

/-- 1.1.3.5 #21 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion_not_holds_real : ¬rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion h
    (by simp [rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion, List.lookup])
    (fun s => 1)
    (by real_defined [rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational, Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational,
        Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values])
  real_defined [rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion, substitutedValueAtWithPowers, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational,
    Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values] at hΦ

/-- 1.1.3.5 #22 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion_not_holds_real : ¬rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion h
    (by simp [rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion, List.lookup])
    (fun s => 1)
    (by real_defined [rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational, Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational,
        Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values])
  real_defined [rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion, substitutedValueAtWithPowers, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational,
    Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values] at hΦ

/-- 1.1.3.5 #5 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion_not_holds_real : ¬rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion h
    (by simp [rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion, List.lookup])
    (fun s => 1)
    (by real_defined [rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational, Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational, Toolkit.real_toInt_thirds_and_quarters_ne_some,
        Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values])
  real_defined [rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion, substitutedValueAtWithPowers, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational,
    Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values] at hΦ

/-- 1.1.3.5 #9 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion_not_holds_real : ¬rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion h
    (by simp [rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion, List.lookup])
    (fun s => 1)
    (by real_defined [rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational, Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational, Toolkit.real_toInt_thirds_and_quarters_ne_some,
        Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values])
  real_defined [rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion, substitutedValueAtWithPowers, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational,
    Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.5 #1: rewriting as the same integral. -/
theorem rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluated.conditions
      rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluated.body rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluated.result
      rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluated_holds_real : rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluated_holds_complex : rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy _root_.OSR.Rubi.rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion _root_.OSR.Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion _root_.OSR.Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.5 #10: `(e + f x^2) / (c + d x^2)` in partial fractions. -/
theorem rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate.body
      rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hA, hC⟩ := hF
  have hC0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hC.self_of_nhds
  refine ⟨⟨hA, hC⟩, fun Φ h1 h2 => ⟨Or.inl hcs, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  field_simp
  ring

theorem rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.2.5 #11: the factor `e + f x^2` is distributed. -/
theorem rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.conditions rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.body
      rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.result rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  refine ⟨hF, fun Φ h1 h2 => ?_⟩
  exact ((h1.const_mul _).add (h2.const_mul _)).congr_deriv (by ring)

theorem rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_holds_real : rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_holds_complex : rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  rubi01_01_02_05Rule011TwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.productOfThreeBinomialPowersPKR
  _root_.OSR.Toolkit.productOfThreeBinomialPowersPQMinusOneR _root_.OSR.Toolkit.productOfBinomialPowersKAndQ _root_.OSR.Toolkit.productOfBinomialPowersPAndQTimesBinomial _root_.OSR.Toolkit.integrandsOfBinomialPowersPAndPPlusOne
  _root_.OSR.Toolkit.quotientDByBPowerQ _root_.OSR.Toolkit.binomialPowerPPlusQTimesBinomialPowerR _root_.OSR.Toolkit.productOfBinomialPowersQAndR _root_.OSR.Toolkit.aPowerP
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #24: one division step in both `c + d x^2` and `e + f x^2`. -/
theorem rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.conditions
      rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.body
      rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.result rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hD⟩ := hcs
  have hr : b * c + -(a * d) ≠ 0 := fun h => hD (by simp [h])
  obtain ⟨⟨hC, hE⟩, hA⟩ := hF
  have hA0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (2) hx
  push_cast at hCi
  have hEi := hE.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hEi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (b * (b * e + -(a * f)) * ((b * c + -(a * d)) ^ 2)⁻¹)).add
    (h2.const_mul (-((b * c + -(a * d)) ^ 2)⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (2) hC0 (show q + 2 = q + ((2 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq_pow_mul_zpow (-1) hE0
    (show r + -1 = r + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t ^ 2) q = U, P.pow (e + f * t ^ 2) r = V
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  generalize hzE : e + f * t ^ 2 = Ez at hE0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hzE]
  rw [← hs]
  ring

theorem rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_real : rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_complex : rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #25: one division step, lowering the exponent of `c + d x^2`. -/
theorem rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.body
      rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hb⟩ := hcs
  obtain ⟨⟨hC, hE⟩, hA⟩ := hF
  have hA0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (d * b⁻¹)).add (h2.const_mul ((b * c + -(a * d)) * b⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow (-1) hC0 (show q + -1 = q + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t ^ 2) q = U, P.pow (e + f * t ^ 2) r = V
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  ring

theorem rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #12: partial fractions in `x^2`. -/
theorem rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.conditions
      rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.body
      rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.result rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hR, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, (a + b * x ^ 2 ≠ 0 ∧ c + d * x ^ 2 ≠ 0) ∧ I.root (e + f * x ^ 2) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => by simpa using K.ne_zero _ _ h
  obtain ⟨⟨hA0, hC0⟩, hR0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨hR, hz.mono fun x h => Or.inl (And.intro h.1.1 h.2)⟩, hR, hz.mono fun x h => Or.inl
    (And.intro h.1.2 h.2)⟩,
    fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (b * (b * c + -(a * d))⁻¹)).add
    (h2.const_mul (-(d * (b * c + -(a * d))⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  generalize I.root (e + f * t ^ 2) 2 = R at hR0 ⊢
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hcs ⊢
  field_simp
  rw [← hzA, ← hzC]
  rw [← hs]
  ring

theorem rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_real : rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_complex : rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_05Rule012OneOverProductOfTwoQuadraticBinomialsAndSqrtQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #13: partial fractions in `x^2`, `a = 0`. -/
theorem rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.body
      rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hc⟩ := hcs
  obtain ⟨hR, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, (x ^ 2 ≠ 0 ∧ c + d * x ^ 2 ≠ 0) ∧ I.root (e + f * x ^ 2) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h =>
      let h' := mul_ne_zero_iff.1 (K.ne_zero _ _ h)
      ⟨mul_ne_zero_iff.1 h'.1, h'.2⟩
  obtain ⟨⟨hA0, hC0⟩, hR0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨hR, hz.mono fun x h => Or.inl (And.intro h.1.1 h.2)⟩, hR, hz.mono fun x h => Or.inl
    (And.intro h.1.2 h.2)⟩,
    fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (c⁻¹)).add (h2.const_mul (-(d * c⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  generalize I.root (e + f * t ^ 2) 2 = R at hR0 ⊢
  generalize t ^ 2 = T at *
  generalize hzC : c + d * T = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion, rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion_holds_complex : rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion, rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion_holds_real : rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion, rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion_holds_real_integer_exponents : rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion, rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion, rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion_holds_real_integer_exponents : rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion, rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion_holds_complex : rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion_holds_real_integer_exponents : rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion_holds_complex : rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion_holds_real : rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion_holds_real_integer_exponents : rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansion.conditions rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansion.body rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansion.result rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn1 : I.root (c + d
      * x ^ 2) 2 ≠ 0 := fun h => H9 (by linear_combination I.root (a + b * x ^ 2) 2 * h)
  refine ⟨⟨⟨H7, H8, hn1⟩, ⟨H7, H8⟩, H9⟩, ⟨H4, H4⟩, ?_⟩
  have hn3 : I.root (a + b
      * x ^ 2) 2 ≠ 0 := fun h => H9 (by linear_combination I.root (c + d * x ^ 2) 2 * h)
  have hs1 := L.root_sq _ H7
  generalize I.root (a + b * x ^ 2) 2 = X1 at *
  generalize I.root (c + d * x ^ 2) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansion_holds_real : rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansion_holds_complex : rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion.conditions rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion.body rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion.result rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨-, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (c + d * x ^ 2) 2
      * (c + d * x ^ 2)) 1 H7
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * (a + b
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))) (H9)
  refine ⟨⟨⟨H8, hr1, hn1⟩, H8, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))⟩, ⟨pow_ne_zero _ (H6),
      pow_ne_zero _ (H6)⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hs1 := L.root_sq _ hr1
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion_holds_real : rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion_holds_complex : rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.conditions rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.body rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.result rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨⟨H1, Hg1⟩, ⟨H2, Hg2⟩, H3, H4, H5, H6, H7, H8⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hr1 : c + d * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := c) (b := d) 1 (f := fun y => c + d * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨H, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H3 H4
  have hn2 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * (a + b
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero H9 hr1)) (H11)
  refine ⟨⟨⟨H10, H9, (L.root_ne_zero H9 hr1)⟩, H10, H9, hn2⟩, ⟨H8, H8⟩, ?_⟩
  have hr2 : e + f * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := e) (b := f) 1 (f := fun y => e + f * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H⟩, _⟩ := hy
      exact H) (fun y => by ring) H5 H6
  have hx1 : I.root (e + f * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H10 hr2)
  have hx2 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H9 hr1)
  have hs1 := L.root_sq _ H9
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_real : rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_complex : rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.conditions rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.body rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.result rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hr1 : c + d * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := c) (b := d) 1 (f := fun y => c + d * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨H, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H1 H2
  have hn2 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * (a + b
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hr1)) (H9)
  refine ⟨⟨⟨H8, H7, (L.root_ne_zero H7 hr1)⟩, H8, H7, hn2⟩, ⟨H6, H6⟩, ?_⟩
  have hr2 : e + f * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := e) (b := f) 1 (f := fun y => e + f * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H⟩, _⟩ := hy
      exact H) (fun y => by ring) H3 H4
  have hx1 : I.root (e + f * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H8 hr2)
  have hx2 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hr1)
  have hs1 := L.root_sq _ H7
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_real : rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_complex : rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex

/-- RUBI 1.1.3.5 #16, with b e - a f ≠ 0. -/
def rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.gt (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "f") (.pow (.var "e") (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)]
  priority := 200595
  description := "RUBI 1.1.3.5 #16"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:16" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#16"

theorem rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate.body rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨H1, Hg1⟩, ⟨H2, Hg2⟩, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : I.root (c + d
      * x ^ 2) 2 ≠ 0 := fun h => H12 (by linear_combination (I.root (e + f * x ^ 2) 2 * (a + b * x ^ 2)) * h)
  have hn2 : I.root (e + f
      * x ^ 2) 2 ≠ 0 := fun h => H12 (by linear_combination (I.root (c + d * x ^ 2) 2 * (a + b * x ^ 2)) * h)
  have hn3 : I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 = I.root (c + d * x ^ 2) 2
        * I.root (e + f * x ^ 2) 2 by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * x ^ 2 ≠ 0 := fun h => H12 (by linear_combination (I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2) * h)
  have hn5 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * (a + b
        * x ^ 2) by ring]
    exact mul_ne_zero (hn1) (hn4)
  refine ⟨⟨⟨⟨H10, H11⟩, hn3⟩, H11, H10, hn5⟩, ⟨H9, H9⟩, ?_⟩
  have hn6 : a + b * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hs1 := L.root_sq _ H11
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  obtain rfl : e = -(f * x ^ 2) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : b * (-(f * x ^ 2) + X2 ^ 2) + -1 * a * f = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion.conditions rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion.body rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion.result rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨-, H1, H2, H3, H4, H5, H6⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H7, H8, H9⟩ := hF
  have hr1 : c + d * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := c) (b := d) 1 (f := fun y => c + d * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨H, _, _⟩ := hy
      exact H) (fun y => by ring) H1 H2
  have hr2 : e + f * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := e) (b := f) 1 (f := fun y => e + f * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨_, H, _⟩ := hy
      exact H) (fun y => by ring) H5 H6
  have hn1 : I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 = I.root (c + d * x ^ 2) 2
        * I.root (e + f * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hr1)) ((L.root_ne_zero H8 hr2))
  have hn2 : a + b * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (e + f * x ^ 2) 2 * h)
  have hn3 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 * (a + b * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hr1)) ((L.root_ne_zero H8 hr2))) (hn2)
  refine ⟨⟨⟨⟨H7, H8⟩, hn1⟩, ⟨H7, H8⟩, hn3⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hr1)
  have hx2 : I.root (e + f * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H8 hr2)
  have hn4 : a + b * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hs1 := L.root_sq _ H7
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion_holds_real : rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion.HoldsForAllExponents .real := rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion_holds_complex : rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion.HoldsForAllExponents .complex := rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion_holds_of_laws InterpretationLawsNearPoint.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.conditions rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.body rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.result rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q,
      env "e" = e, env "f" = f at *
  obtain ⟨Ho1, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * b * 2 * (p + 1) ≠ 0 := by
    rw [show a * b * 2 * (p + 1) = 2 * a * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)) (hn1)
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H8⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (c + d * x ^ 2) q = X2 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction` where the denominators of the result are not zero. -/
def rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate : CalculusRule := {rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction with
  id := rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
      (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.conditions rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.body
        rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.result rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q,
      env "e" = e, env "f" = f at *
  obtain ⟨Ho1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x ^ 2) (e := q + 1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x ^ 2) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ 2) q) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H8 (by linear_combination h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : a * 2 * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show a * 2 * (b * c + -1 * a * d) * (p + 1) = (-2) * (a * d - b * c) * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H1)) (hn2)
  refine ⟨⟨hp1.1, H10⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn5 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (c + d * x ^ 2) q = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_real : rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_complex : rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.conditions rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.body rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.result rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q,
      env "e" = e, env "f" = f at *
  obtain ⟨Hg1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H9, hp4.1⟩, ⟨⟨⟨hp1.1, H10⟩, mul_ne_zero (H3) (H1)⟩, mul_ne_zero (H3) (H1)⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (c + d * x ^ 2) q = X2 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : 2 * (p + q + 1) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
