module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_07.StatedRules003To029
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

/-- #15: remove the selector tests not used in the substitution. -/
def rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors : CalculusRule :=
  { rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution with
    id := "integration.rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors"
    conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
      .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads : List HeadSemantics := []

theorem rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.x rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.conditions rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.body rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.result
      rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.integrals rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sec A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.int 1) (.inv K (.mul (.var (m := "f") (by decide) (by decide))
      (.pow_int (z := 2 * jm + 1) K s hδ (.var (m := "m") (by decide) (by decide)) hm)) (mul_ne_zero
      h0f (zpow_ne_zero _ hδ))))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hcos, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), evalWithPowers I P env (.fn "ff"
      (.args [.var "e", .var "f"])), 1, (I.fn .sec) u, hδ, one_ne_zero, (A.sec_eq u ▸ inv_ne_zero
      hcos), rfl, fun N ha hb hc' ht hφ => ⟨-2 * jm - 2, 0, ?_, ?_⟩⟩
    · rw [show N.a ^ (-2 * jm - 2 : ℤ) = (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])) ^
      (2 * jm + 1 : ℤ))⁻¹ * evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])) ^ (-1 : ℤ) from (by
          rw [ha, ← zpow_neg, ← zpow_add₀ hδ]
          congr 1
          ring)
      , hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * (I.fn .sec)
      u) ((I.fn .sec) u) (by field_simp)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = (I.fn .sec) u := congrArg ((I.fn .sec)) hφ
    have fx : Function.update env "x" ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      (I.fn .sec) u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial,
      ha, hb, ht, mul_comm])
    have hq := (TrigPair.sec (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : (-1) + (I.fn .sec) u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 (-1) := (congrArg I.sin hφ).trans (by
          rw [A.sin_eq_tan_mul_cos _ hcos]
          simp [MonomialBases.monomial, hc', ht, A.sec_eq, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vsin hm (.of_equalValues (.pow (.app2 _ (S.var
      (by decide)) (.app2 _ (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (S.var (by
      decide)) (by decide)))) (S.var (by decide)) (by decide)))) (.pow K (.add_square S K ⟨trivial,
      by simp only [evalWithPowers, Int.cast_neg, Int.cast_one]⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "m") hm
      (by decide)) (.mul (.lit (-1)) (.lit 1))) (jm) (by ring)))) (.pow K (.pow K (.var fx) (.add
      (S.hasIntegerValue_variable (m := "m") hm (by decide)) (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring)
      (by ring)


theorem rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩


theorem rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩


/-- #20: remove the selector tests not used in the substitution. -/
def rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors : CalculusRule :=
  { rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitution with
    id := "integration.rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors"
    conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
      .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads : List HeadSemantics := []

theorem rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.x rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.conditions rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.body rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.result
      rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.integrals rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sec A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.int 1) (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "m" (by decide) hF)
    refine ⟨hcos, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), evalWithPowers I P env (.fn "ff"
      (.args [.var "e", .var "f"])), 1, (I.fn .sec) u, hδ, one_ne_zero, (A.sec_eq u ▸ inv_ne_zero
      hcos), rfl, fun N ha hb hc' ht hφ => ⟨-1, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * (I.fn .sec)
      u) ((I.fn .sec) u) (by field_simp)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = (I.fn .sec) u := congrArg ((I.fn .sec)) hφ
    have fx : Function.update env "x" ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      (I.fn .sec) u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial,
      ha, hb, ht, mul_comm])
    have hq := (TrigPair.sec (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : (-1) + (I.fn .sec) u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.tan hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vtan hm (.of_equalValues (.pow (.app2 _ (S.var
      (by decide)) (.app2 _ (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (S.var (by
      decide)) (by decide)))) (S.var (by decide)) (by decide)))) (.pow K (.add_square S K ⟨trivial,
      by simp only [evalWithPowers, Int.cast_neg, Int.cast_one]⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "m") hm
      (by decide)) (.mul (.lit (-1)) (.lit 1))) (jm) (by ring)))) (.pow K (.var fx) (.lit (-1)))) (by
      ring) (by ring) (by ring) (by ring)


theorem rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩


theorem rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩


end OSR.Rubi
