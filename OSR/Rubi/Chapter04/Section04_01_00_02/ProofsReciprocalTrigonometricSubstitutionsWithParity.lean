module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedRules001To025
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.MonomialCarry

@[expose] public section
noncomputable section

/-! # Reciprocal trigonometric substitutions with parity and slope -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The change of variable retains its parity and its nonzero slope. -/
def rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitutionWithParityAndSlope : CalculusRule := { rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution with
  id := "integration.rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitutionWithParityAndSlope"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:17"
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))), .ne (.var "f") (.int 0)] }

theorem rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitutionWithParityAndSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitutionWithParityAndSlope.x rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitutionWithParityAndSlope.conditions rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitutionWithParityAndSlope.body rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitutionWithParityAndSlope.result
      rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitutionWithParityAndSlope.integrals rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitutionWithParityAndSlope.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.var (m := "f") (by decide) (by decide))
      h0f))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    refine ⟨hcos, hcos, 1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * I.tan u) (I.tan u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.tan u) "x" = I.tan u := (Function.update_self
      ..).trans (one_mul _)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : 1 + I.tan u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [MonomialBases.monomial, hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_left (m := "m") K vsec hm (.of_equalValues (.pow (.app2 _ (S.var (by
      decide)) (.expression_to_variable (hT.trans hy.symm))) (S.var (by decide)) (by decide)))) (.pow K
      (.add_square_var K hy ⟨trivial, Int.cast_one⟩ q1) (.add (.half K (S.hasIntegerValue_variable (m := "m") hm (by
      decide)) (jm) (by ring)) (.mul (.lit (-1)) (.lit 1))))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitutionWithParityAndSlope_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitutionWithParityAndSlope .real :=
  rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitutionWithParityAndSlope_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitutionWithParityAndSlope_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitutionWithParityAndSlope .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitutionWithParityAndSlope_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
