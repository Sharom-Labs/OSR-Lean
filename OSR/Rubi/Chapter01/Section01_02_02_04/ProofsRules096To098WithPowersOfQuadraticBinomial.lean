module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules085To100OfXPowerOverQuadraticBinomialAndSqrtQuartic
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate : CalculusRule := {rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion with
  id := rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.id ++ "Nondegenerate", conditions := [] ++ [.ne (.var "e") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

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

theorem rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_complex : rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_of_laws InterpretationLaws.complex .complex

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

theorem rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_complex : rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex_integer_exponents : rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real_integer_exponents : rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_real_integer_exponents
