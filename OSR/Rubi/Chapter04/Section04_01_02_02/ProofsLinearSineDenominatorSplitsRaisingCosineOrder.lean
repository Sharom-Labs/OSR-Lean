module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules065To081WithPowersOfSinAndLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Raise the cosine order in a split over linear sine -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The split without any order or integrality test. -/
def rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion with
  id := "integration.rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.conditions rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.body
      rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.result rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions, rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hg2 := (mul_ne_zero_iff.mp hb10).1
  have hg1 : ¬g ^ 2 = 0 := pow_ne_zero 2 hg2
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).add ((h2.const_mul _).neg)).add ((h3.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_two _ hb20, K.pow_add_neg_one _ hb20, K.pow_add_two _ hb10]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  grind

theorem rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- The split without any order or integrality test. -/
def rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion with
  id := "integration.rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.conditions rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.body
      rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.result rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions, rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hg2 := (mul_ne_zero_iff.mp hb10).1
  have hg1 : ¬g ^ 2 = 0 := pow_ne_zero 2 hg2
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).neg).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20, K.pow_add_two _ hb10]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  grind

theorem rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- The split without any order or integrality test. -/
def rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion with
  id := "integration.rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.conditions rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.body
      rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.result rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions, rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hg2 := (mul_ne_zero_iff.mp hb10).1
  have hg1 : ¬g ^ 2 = 0 := pow_ne_zero 2 hg2
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_two _ hb10]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  grind

theorem rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end OSR.Rubi
