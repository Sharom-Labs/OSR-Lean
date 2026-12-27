module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To016WithPowersOfCosAndLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Splitting a linear sine factor without exponent selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The written split with only the formula equations and denominator guards. -/
def rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion with
  id := "integration.rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionWithDenominatorConditions"
  conditions := [] }

theorem rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x"
      rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionWithDenominatorConditions.conditions rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionWithDenominatorConditions.body
      rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionWithDenominatorConditions.result rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionWithDenominatorConditions.integrals := by
  intro env _ t hF
  simp [rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionWithDenominatorConditions, rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f,
    env "p" = p, env "n" = n at *
  obtain ⟨hp, hn⟩ := hF
  have hd : d ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hn.self_of_nhds)
  simp only [K.pow_neg_one]
  have hn' : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.sin (e + f * x)) (n + 1) :=
    hn.mono fun x h => K.defined_of_eq_add_int 1 h (by push_cast; ring)
  have hs := K.pow_eq_pow_mul_of_eq_add_nat (K.ne_zero _ _ hn.self_of_nhds)
    (n + 1) n 1 (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨Or.inl hd, ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_⟩⟩
  rw [hs, pow_one]
  field_simp

theorem rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- The written split with only the formula equations and denominator guards. -/
def rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion with
  id := "integration.rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (K : PowerDerivativeLaws I P) (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x"
      rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.conditions rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.body
      rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.result rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.integrals := by
  intro env hc t hF
  simp [rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions, rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f,
    env "p" = p, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hp, hn⟩, hz⟩ := hF
  have hd : d ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hn.self_of_nhds)
  have hbase : a + b * I.sin (e + f * t) ≠ 0 :=
    hz.self_of_nhds.elim id (K.ne_zero _ _)
  have hab : a ^ 2 = b ^ 2 := by linear_combination hc
  have ha : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using hab.symm
    exact hbase (by simp [ha, hb])
  have hb : b ≠ 0 := by
    intro hb
    have ha0 : a = 0 := by simpa [hb] using hab
    exact ha ha0
  have hcos := K.ne_zero _ _ hp.self_of_nhds
  have hp' : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (e + f * x)) (p + -2) :=
    hp.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hn' : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.sin (e + f * x)) (n + 1) :=
    hn.mono fun x h => K.defined_of_eq_add_int 1 h (by push_cast; ring)
  have hs := K.pow_eq_pow_mul_of_eq_add_nat (K.ne_zero _ _ hn.self_of_nhds)
    (n + 1) n 1 (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨⟨Or.inl ha, Or.inl ⟨hb, hd⟩⟩,
    ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_⟩⟩
  rw [hs, pow_one, K.pow_eq_pow_mul_of_eq_add_nat hcos p (p + -2) 2 (by push_cast; ring)]
  have hsc := fc.sq (e + f * t)
  generalize I.cos (e + f * t) = C at *
  generalize I.sin (e + f * t) = S at *
  generalize P.pow C (p + -2) = U at *
  generalize P.pow (d * S) n = V at *
  field_simp
  linear_combination -a * b * U * V * hsc - U * V * S * hc

theorem rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
