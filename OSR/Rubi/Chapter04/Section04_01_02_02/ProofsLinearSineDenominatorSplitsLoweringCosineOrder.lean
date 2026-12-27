module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules068To069OfCosPowerAndSinPowerAndLinearInSinByExpansion
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules070To072OfCosPowerAndSinPowerAndLinearInSinByExpansion
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Lower the cosine order in a split over linear sine -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The split without any order or integrality test. -/
def rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate with
  id := "integration.rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions"
  conditions := [.ne (.var "a") (.int 0)] }

theorem rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.conditions
      rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.body
      rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.result rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions, rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hn2 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd := (mul_ne_zero_iff.mp hb20).1
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬d = 0 := hd
  have hg3 : ¬d ^ 2 = 0 := pow_ne_zero 2 hd
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).add ((h2.const_mul _).neg)).add ((h3.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_two _ hb10, K.pow_add_one _ hb20, K.pow_add_two _ hb20]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  field_simp
  subst hz1 hz2 hz3
  grind

theorem rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- The split without any order or integrality test. -/
def rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate with
  id := "integration.rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)] }

theorem rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.conditions
      rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.body
      rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.result rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions, rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd := (mul_ne_zero_iff.mp hb20).1
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := hd
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_two _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  field_simp
  subst hz1 hz2 hz3
  grind

theorem rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- The split without any order or integrality test. -/
def rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate with
  id := "integration.rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.conditions
      rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.body
      rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.result rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions, rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hn2 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_two _ hb10]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  field_simp
  subst hz1 hz2 hz3
  grind

theorem rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end OSR.Rubi
