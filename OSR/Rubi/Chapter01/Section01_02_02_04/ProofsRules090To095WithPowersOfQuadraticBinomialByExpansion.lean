module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules085To100OfXPowerOverQuadraticBinomialAndSqrtQuartic
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate : CalculusRule := {rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion with
  id := rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.id ++ "Nondegenerate", conditions := [] ++ [.ne (.var "e") (.int 0)]}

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
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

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

theorem rubi01_02_02_04Rule092XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_off_all_cuts : rubi01_02_02_04Rule092XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_04Rule092XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.complex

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

theorem rubi01_02_02_04Rule091XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_off_all_cuts : rubi01_02_02_04Rule091XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_04Rule091XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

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

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi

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

theorem rubi01_02_02_04Rule093XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_off_all_cuts : rubi01_02_02_04Rule093XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_04Rule093XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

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

theorem rubi01_02_02_04Rule094XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_off_all_cuts : rubi01_02_02_04Rule094XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_04Rule094XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
