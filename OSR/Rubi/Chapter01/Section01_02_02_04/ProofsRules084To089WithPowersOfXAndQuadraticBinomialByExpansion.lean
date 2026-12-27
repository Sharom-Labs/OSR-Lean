module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules085To100OfXPowerOverQuadraticBinomialAndSqrtQuartic
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate : CalculusRule := {rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion with
  id := rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.id ++ "Nondegenerate", conditions := [.ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0))] ++ [.ne (.var "e") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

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

theorem rubi01_02_02_04Rule086XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex : rubi01_02_02_04Rule086XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule086XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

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

theorem rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion .complex :=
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

theorem rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.heads rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule087XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex_integer_exponents : rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real_integer_exponents : rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_real_integer_exponents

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

theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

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

theorem rubi01_02_02_04Rule085XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex : rubi01_02_02_04Rule085XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_04Rule085XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
