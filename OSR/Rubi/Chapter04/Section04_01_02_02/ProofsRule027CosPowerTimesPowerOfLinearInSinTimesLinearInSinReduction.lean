module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules017To031WithPowersOfCosAndLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi4122r27` with the condition `f ≠ 0`. -/
def rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate : CalculusRule :=
  { rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction with
    id := rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .or (.gt (.int (-1)) (.var "m")) (.int (.app2 .add (.var "m") (.var "p"))),
    .or (.gt (.int (-1)) (.var "m")) (.gt (.int 0) (.app2 .add (.var "m") (.var "p"))),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.int 0)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.2 #27: raising `m` by 1. -/
theorem rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions
      rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.body
        rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.result
      rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, -, -, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬g = 0 := by grind
  have hg3 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : 2 * m + p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real : rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_complex : rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_off_all_cuts

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_complex : rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction, rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_real : rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction, rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_02Rule027CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real.off_all_cuts_real
