module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To016WithPowersOfCosAndLinearInSin
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.Sine
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_zero
open OSR OSR.Calculus Filter Topology

def Section04_01_02_02.sampleWithPThreeAndABNOne {K : Type} [OfNat K 3] [One K] [Zero K] (s : String) : K :=
  if s = "p" then 3 else if s = "n" ∨ s = "a" ∨ s = "b" then 1 else 0

end

section
open Calculus

def rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionListCopy : CalculusRule := { rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionListCopyCopy with
  conditions := [(Condition.int (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "p") (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.integerExpression 1))) (Toolkit.powerExpression (Toolkit.integerExpression 2) (Toolkit.integerExpression (-1))))), (.eq (Toolkit.sumExpression (Toolkit.powerExpression (Toolkit.variableExpression
    "a") (Toolkit.integerExpression 2)) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.powerExpression (Toolkit.variableExpression "b") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression 0)), (Condition.int (Toolkit.variableExpression "n")), (.or (.or (.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0))
    (.ge (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "n")) (Toolkit.variableExpression "p"))) (.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0))), (.or (.or (.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0)) (.ge (Toolkit.productExpression (Toolkit.integerExpression
    (-1)) (Toolkit.variableExpression "n")) (Toolkit.variableExpression "p"))) (.ge (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "p")) (Toolkit.variableExpression "n"))), (.or (.or (.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0)) (.gt (Toolkit.sumExpression
    (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "p")) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.integerExpression 3))) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "n")))) (.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0))), (.or (.or (.gt (Toolkit.variableExpression
    "n") (Toolkit.integerExpression 0)) (.gt (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "p")) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.integerExpression 3))) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "n")))) (.ge (Toolkit.productExpression (Toolkit.integerExpression
    (-1)) (Toolkit.variableExpression "p")) (Toolkit.variableExpression "n"))), (.or (.or (.gt (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "p") (Toolkit.integerExpression 1)) (Toolkit.powerExpression (Toolkit.integerExpression 2) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "n")) (.ge (Toolkit.productExpression
    (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "n")) (Toolkit.variableExpression "p"))) (.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0))), (.or (.or (.gt (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "p") (Toolkit.integerExpression 1)) (Toolkit.powerExpression (Toolkit.integerExpression 2) (Toolkit.integerExpression
    (-1)))) (Toolkit.variableExpression "n")) (.ge (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "n")) (Toolkit.variableExpression "p"))) (.ge (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "p")) (Toolkit.variableExpression "n"))), (.or (.or
    (.gt (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "p") (Toolkit.integerExpression 1)) (Toolkit.powerExpression (Toolkit.integerExpression 2) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "n")) (.gt (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "p")) (Toolkit.productExpression (Toolkit.integerExpression (-1))
    (Toolkit.integerExpression 3))) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "n")))) (.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0))), (.or (.or (.gt (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "p") (Toolkit.integerExpression 1)) (Toolkit.powerExpression (Toolkit.integerExpression 2)
    (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "n")) (.gt (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "p")) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.integerExpression 3))) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "n")))) (.ge (Toolkit.productExpression
    (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "p")) (Toolkit.variableExpression "n"))),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)] }

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution.x rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution.conditions rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution.body rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution.result
      rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution.integrals rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have he : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 1) rfl)).2.2
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jp, hp⟩ := exists_odd_int_eq_parameter K (m := "p") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0p : env "p" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.mul (.pow_int (z := 2 * jp + 1) K (.var
      (m := "b") (by decide) (by decide)) h0b (.var (m := "p") (by decide) (by decide)) hp) (.var (m
      := "f") (by decide) (by decide))) (mul_ne_zero (zpow_ne_zero _ h0b) h0f)))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "p" (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hr0 : (env "a" + env "b" * I.sin u) ≠ 0 := (congrArg (fun w => env "a" + env "b" * I.sin
      w) hφ0) ▸ K.base_ne_zero_of_pow_defined (m := "m") (e := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (by decide) hF
    refine ⟨trivial, hcos, (env "a" + env "b" * I.sin u), (env "b"), 1, hr0, h0b, one_ne_zero, by
      rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, -2 * jp, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jp : ℤ) = ((env "b") ^ (2 * jp + 1 : ℤ))⁻¹ * (env "b") ^ (1 : ℤ)
      from (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0b]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * I.sin u) (env "b" * I.sin u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.sin u) "x" = env "b" * I.sin u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.sin u := congrArg (fun w => env
      "b" * I.sin w) hφ
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have g1 : (env "a" + (((-1 : ℤ) : 𝕜) * (env "b" * I.sin u))) = N.monomial (-1) 2 2 0 := N.mon_of_mul
      ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat]
          linear_combination he)
      hq
    have g2 : (env "a" + (env "b" * I.sin u)) = N.monomial 1 0 0 0 := N.eq_monomial_first_base ha
    have vg2 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "a" + (env "b" * I.sin w))) hφ).trans g2
    have vcos : evalWithPowers I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.cos hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.mul (.div_factor_right (.mul_power_left (m := "p") K vcos hp (.shift_exponent (m := "m") (z := jp) K
      (.app2 _ (S.var (by decide)) (.expression_to_variable (hT.trans hy.symm))) vg2 ⟨trivial, ⟨⟨trivial, ⟨trivial,
      trivial⟩⟩, ((ConstantValue.inv K (.int 2) (by norm_num)) _ (.update (x := "x") (N := "I1") _)).1⟩⟩
      (show (env "m" + ((env "p" + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜))) * P.pow (((2 : ℤ) : 𝕜)) ((-1 :
      ℤ) : 𝕜))) = env "m" + ((jp : ℤ) : 𝕜) from (by
          rw [hp]
          push_cast
          rw [K.pow_neg_one]
          ring))))
      (.pow K ⟨⟨trivial, ⟨trivial, trivial⟩⟩, g1⟩ (.half K (.add (S.hasIntegerValue_variable (m := "p") hp (by
      decide)) (.mul (.lit (-1)) (.lit 1))) (jp) (by ring)))) (.of_equalValues (.pow (.of_value ⟨trivial,
      ⟨⟨trivial, ((ConstantValue.inv K (.var (m := "b") (by decide) (by decide)) h0b) _ (.update (x := "x")
      (N := "I1") _)).1⟩, trivial⟩⟩ (.trans (show (env "c" + ((env "d" * P.pow (env "b") ((-1 : ℤ) :
      𝕜)) * (env "b" * I.sin u))) = (env "c" + (env "d" * I.sin u)) from (by
          push_cast
          rw [K.pow_neg_one]
          field_simp))
      (congrArg (fun w => (env "c" + (env "d" * I.sin w))) hφ).symm)) (S.var (by decide)) (by
      decide)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution .real :=
  rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution.x rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution.conditions rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution.body rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution.result
      rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution.integrals rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jp, hp⟩ := exists_odd_int_eq_parameter K (m := "p") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0p : env "p" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.mul (.pow_int (z := 2 * jp + 1) K (.var
      (m := "b") (by decide) (by decide)) h0b (.var (m := "p") (by decide) (by decide)) hp) (.var (m
      := "f") (by decide) (by decide))) (mul_ne_zero (zpow_ne_zero _ h0b) h0f)))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "p" (by decide) hF
    refine ⟨trivial, hcos, 1, env "b", 1, one_ne_zero, h0b, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, -2 * jp, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jp : ℤ) = (env "b" ^ (2 * jp + 1 : ℤ))⁻¹ * env "b" ^ (1 : ℤ) from
      (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0b]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * I.sin u) (env "b" * I.sin u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.sin u) "x" = env "b" * I.sin u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.sin u := congrArg (fun w => env
      "b" * I.sin w) hφ
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : env "b" ^ 2 - (env "b" * I.sin u) ^ 2 = N.monomial 0 2 2 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vcos : evalWithPowers I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.cos hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul (.mul_power_left (m := "p") K vcos hp (.of_equalValues (.pow (.app2 _ (S.var
      (by decide)) (.expression_to_variable (hT.trans hy.symm))) (S.var (by decide)) (by decide)))) (.of_equalValues (.pow
      (.of_value ⟨trivial, ⟨⟨trivial, ((ConstantValue.inv K (.var (m := "b") (by decide) (by decide)) h0b) _
      (.update (x := "x") (N := "I1") _)).1⟩, trivial⟩⟩ (.trans (show (env "c" + ((env "d" * P.pow
      (env "b") ((-1 : ℤ) : 𝕜)) * (env "b" * I.sin u))) = (env "c" + (env "d" * I.sin u)) from (by
          push_cast
          rw [K.pow_neg_one]
          field_simp))
      (congrArg (fun w => (env "c" + (env "d" * I.sin w))) hφ).symm)) (S.var (by decide)) (by
      decide)))) (.pow K (.sub_square_var K hy (S.square (m := "b") K (by decide)) q1) (.half K (.add
      (S.hasIntegerValue_variable (m := "p") hp (by decide)) (.mul (.lit (-1)) (.lit 1))) (jp) (by ring)))) (by ring)
      (by ring) (by ring) (by ring)

theorem rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution .real :=
  rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion.conditions rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion.body rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion.result rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, hq1, ⟨k2, rfl⟩, -, -, Ho1, -, -, -, Ho2, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = 2 * (k1 : 𝕜) + 1 := by linear_combination 2 * hi1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hz1 : I.cos (e + f * x) ^ (2 * k1 + 1) = (I.cos (e + f * x) ^ k1) ^ 2 * I.cos (e + f * x) :=
      zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 2 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.cos (e + f * x)) (e := 2 * (k1 : 𝕜) + 1) (r := (I.cos
      (e + f * x) ^ k1) ^ 2 * I.cos (e + f * x)) (2 * k1 + 1) (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (hz1)
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination d * h)
  have hp2 := L.pow_eq_of_zpow_eq (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜)) (r := d ^ k2 * I.sin
      (e + f * x) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (by
      rw [show d * I.sin (e + f * x) = d * I.sin (e + f * x) by ring, mul_zpow])
  have hz2 : I.cos (e + f * x) ^ (2 * k1 - 1) = (I.cos (e + f * x) ^ k1) ^ 2 * (I.cos
      (e + f * x))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 2 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := I.cos (e + f * x)) (e := 2 * (k1 : 𝕜) + 1 + -1 * 2) (r := (I.cos
      (e + f * x) ^ k1) ^ 2 * (I.cos (e + f * x))⁻¹) (2 * k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  have hz3 : d ^ (k2 + 1) = d ^ k2 * d := zpow_eq_of_exponent_shift (n := k2) H3 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : I.sin (e + f * x) ^ (k2 + 1) = I.sin (e + f * x) ^ k2 * I.sin (e + f * x) :=
      zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) + 1) (r := d ^ k2 * d * (I.sin
      (e + f * x) ^ k2 * I.sin (e + f * x))) (k2 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show d * I.sin (e + f * x) = d * I.sin (e + f * x) by ring, mul_zpow, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨hp3.1, hp2.1⟩, hp3.1, hp4.1⟩, ⟨H5, mul_ne_zero (H6) (H3)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-((I.cos (e + f * x) ^ k1) ^ 2 * d ^ k2 * I.sin (e + f * x) ^ k2)) /
      (I.cos (e + f * x) * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-((I.cos (e + f * x) ^ k1) ^ 2 * d ^ k2 * I.sin (e + f * x) ^ k2 * I.sin
      (e + f * x))) / (a * b * I.cos (e + f * x) * (a + b * I.sin (e + f * x)))) hq1 ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize d ^ k2 = X4 at *
  generalize X2 ^ k2 = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real : rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
