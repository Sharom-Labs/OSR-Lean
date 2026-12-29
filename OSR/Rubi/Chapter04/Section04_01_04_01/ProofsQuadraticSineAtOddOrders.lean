module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_04_01.StatedRules001To019
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.MonomialCarry

@[expose] public section
noncomputable section

/-! # Cosine substitution for a quadratic-weighted odd sine power

A negative odd order is allowed whenever the original sine base is nonzero.

The residual exponent `(m - 1) / 2` can be a negative integer. The
nonzero sine on the source chart makes the squared residual base nonzero
as well. Neither coefficient of the quadratic weight needs to be nonzero.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

/-- The cosine substitution only needs the odd order and the written slope. -/
def rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitutionAtOddOrder : CalculusRule := { rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitution with
  id := "integration.rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitutionAtOddOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.1 (a+b sin)^m (A+B sin+C sin^2):4"
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))),
    .ne (.var "f") (.int 0)] }

theorem rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitutionAtOddOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitutionAtOddOrder.x rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitutionAtOddOrder.conditions rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitutionAtOddOrder.body rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitutionAtOddOrder.result
      rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitutionAtOddOrder.integrals rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitutionAtOddOrder.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cos A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jm, hm⟩ := exists_eq_two_mul_sub_one_of_half_succ_int K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int (-1)) (.inv K (.var (m := "f") (by decide) (by
      decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨trivial, hsin, 1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * I.cos u) (I.cos u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.cos u) "x" = I.cos u := (Function.update_self
      ..).trans (one_mul _)
    have hq := (TrigPair.cos (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.cos u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have hq2 := ((TrigPair.cos (P := P) A).square u trivial).trans (zpow_ofNat _ 2)
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_left (.mul_power_left (m := "m") K vsin hm (.of_equalValues (.of_value ⟨⟨trivial,
      trivial⟩, ⟨⟨trivial, trivial⟩, (definedWithPowers_square trivial)⟩⟩ (.trans (show ((env "A" + env "C") +
      ((((-1 : ℤ) : 𝕜) * env "C") * P.pow ((1 * I.cos u)) ((2 : ℤ) : 𝕜))) = (env "A" + (env "C" *
      P.pow (I.sin u) ((2 : ℤ) : 𝕜))) from (by
          push_cast
          rw [K.pow_two, K.pow_two]
          linear_combination env "C" * hq2))
      (congrArg (fun w => (env "A" + (env "C" * P.pow (I.sin w) ((2 : ℤ) : 𝕜)))) hφ).symm)))) (.pow K
      (.sub_square_var K hy ⟨trivial, Int.cast_one⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "m") hm (by
      decide)) (.mul (.lit (-1)) (.lit 1))) (jm - 1) (by ring)))) (by ring) (by ring) (by ring) (by
      ring)

theorem rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitutionAtOddOrder_holds_real :
    CalculusRule.HoldsForAllExponents
      rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitutionAtOddOrder .real :=
  rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitutionAtOddOrder_holds_of_laws
    PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitutionAtOddOrder_holds_complex :
    CalculusRule.HoldsForAllExponents
      rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitutionAtOddOrder .complex :=
  .of_off_all_cuts (by decide) <|
    rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitutionAtOddOrder_holds_of_laws
      PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- Values with a vanishing constant coefficient and negative odd order. -/
def oddSineQuadraticSample (s : String) : ℝ :=
  if s = "e" then Real.pi / 2 else if s = "m" then -1 else if s = "A" then 0 else 1

theorem rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitutionAtOddOrder_instance :
    let r := rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitutionAtOddOrder
    (∀ c ∈ r.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real oddSineQuadraticSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update oddSineQuadraticSample "x" 0) r.body := by
  norm_num [rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitutionAtOddOrder, rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitution,
    oddSineQuadraticSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update]

end OSR.Rubi
