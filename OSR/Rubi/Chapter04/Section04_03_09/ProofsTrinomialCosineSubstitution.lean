module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_09.StatedRules009To026
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Cosine substitution for a sine-weighted tangent trinomial

The shifted sine factor supplies the Jacobian; the common cosine power
clears the two tangent denominators at the written integer orders.
-/

namespace OSR.Rubi

/-! Substitutions whose integrand is a monomial in two functions -/

section

open OSR OSR.Calculus OSR.FractionalPower

/-- Keep the powers needed by this chart and the actual slope and scale divisors. -/
def rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors : CalculusRule := { rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitution with
  id := "integration.rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:27"
  conditions := [.ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))), .int (.var "p"),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors.heads : List HeadSemantics := []

private theorem rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors.x rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors.conditions rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors.body rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors.result
      rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors.integrals rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cos A) fun env hc => by
    have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 3) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 4) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hn2 := eq_two_mul_even_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e hδ s (.mul (.mul (.int (-1)) s) (.inv K (.var (m := "e") (by decide) (by decide))
      h0e))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "d" + env "e" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨trivial, hsin, evalWithPowers I P env (.fn "g" (.args [.var "d", .var "e"])), 1, I.cos u, hδ,
      one_ne_zero, hcos, rfl, fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "g" (.args [.var "d", .var "e"])))⁻¹ * I.cos u)
      (I.cos u) (by field_simp)
    have fs : I.cos u = N.monomial 0 0 0 1 := by simp [MonomialBases.monomial, hb, ht]
    have hq := (TrigPair.cos (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.cos u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 (-1) := (congrArg I.tan hφ).trans (by
          rw [A.tan_eq]
          simp [MonomialBases.monomial, hc', ht])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vsin hm (.pow (l := "p") K (.add (.add
      (.div_factor_right (.of_equalValues (S.var (by decide))) (.pow K (.scaled S fs) (.mul (.lit 2) (S.hasIntegerValue_variable (m :=
      "n") hn (by decide))))) (.div_factor_right (.div_factor_right (.mul_power_right (m := "n") K vtan hn (.of_equalValues (S.var
      (by decide)))) (.pow K (.scaled S fs) (S.hasIntegerValue_variable (m := "n") hn (by decide)))) (.pow K
      (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1) (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide))
      (jn) (by ring)))) (by ring) (by ring) (by ring) (by ring)) (.div_factor_right (.mul_power_right (m := "n2") K
      vtan hn2 (.of_equalValues (S.var (by decide)))) (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1)
      (S.hasIntegerValue_variable (m := "n") hn (by decide)))) (by ring) (by ring) (by ring) (by ring)) hp (S.off "p"
      (by decide)))) (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1) (.half K (.add (S.hasIntegerValue_variable
      (m := "m") hm (by decide)) (.mul (.lit (-1)) (.lit 1))) (jm) (by ring)))) (.pow K (.pow K
      (.scaled S fs) (.mul (.mul (.lit 2) (S.hasIntegerValue_variable (m := "n") hn (by decide))) (S.hasIntegerValue_variable (m :=
      "p") hp (by decide)))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors.heads rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors.heads rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

end

end OSR.Rubi
