module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules001To040
public import OSR.Toolkit.BinomialConditions
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_01_02_05.ProofsProportionalBinomials -- shake: keep (export discovers the refutations here)
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowerValues -- shake: keep (named in a real_defined tactic argument)
import OSR.Toolkit.SampleValues -- shake: keep (named in a real_defined tactic argument)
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

def rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate : CalculusRule := {rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion with
  id := rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion.id ++ "Nondegenerate", conditions := [] ++ [.ne (.var "b") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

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
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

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

theorem rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluated_holds_complex : rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion, rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion_holds_real_integer_exponents : rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion, rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents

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

theorem rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansion_holds_complex : rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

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

theorem rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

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

theorem rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_complex : rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
