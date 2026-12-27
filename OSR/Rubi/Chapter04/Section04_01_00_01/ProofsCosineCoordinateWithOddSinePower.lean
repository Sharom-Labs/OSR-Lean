module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedRules002To029
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.MonomialCarry

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The square-coordinate conversion uses the odd-power identity, not the interval of exponents chosen by Rubi. -/
def rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitutionWithoutSelectionTests : CalculusRule :=
  { rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution with
    id := "integration.rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitutionWithoutSelectionTests"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:3"
    conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitutionWithoutSelectionTests_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitutionWithoutSelectionTests.x rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitutionWithoutSelectionTests.conditions rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitutionWithoutSelectionTests.body rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitutionWithoutSelectionTests.result
      rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitutionWithoutSelectionTests.integrals rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitutionWithoutSelectionTests.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cos A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jn, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (by
      have h := hc _ (List.mem_of_getElem? (i := 0) (by rfl))
      simpa only [ConditionHoldsWithPowers, halfPred, DefinedWithPowers, evalWithPowers, Int.cast_neg,
        Int.cast_one, mul_one, and_true, true_and] using h)
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int (-1)) (.inv K (.mul (.var (m := "a") (by decide) (by
      decide)) (.var (m := "f") (by decide) (by decide))) (mul_ne_zero h0a h0f)))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "a") (by decide) (by decide)) h0a _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "n" (by decide) hF
    refine ⟨trivial, hsin, 1, env "a", 1, one_ne_zero, h0a, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "a" * I.cos u) (env "a" * I.cos u) (one_mul _)
    have hy : Function.update env "x" (env "a" * I.cos u) "x" = env "a" * I.cos u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .cos (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "a" * I.cos u := congrArg (fun w => env
      "a" * I.cos w) hφ
    have hq := (TrigPair.cos (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - (env "a" * I.cos u / env "a") ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          rw [mul_div_cancel_left₀ _ h0a]
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_right (m := "n") K vsin hn (.of_equalValues (.pow (.expression_to_variable
      (hT.trans hy.symm)) (S.var (by decide)) (by decide)))) (.pow K (.sub_square_div K hy h0a
      ⟨trivial, Int.cast_one⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "n") hn (by decide)) (.mul (.lit
      (-1)) (.lit 1))) (jn) (by ring)))) (by ring) (by ring) (by ring) (by ring)


theorem rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitutionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitutionWithoutSelectionTests .real :=
  rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitutionWithoutSelectionTests_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitutionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitutionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitutionWithoutSelectionTests_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex


end OSR.Rubi
