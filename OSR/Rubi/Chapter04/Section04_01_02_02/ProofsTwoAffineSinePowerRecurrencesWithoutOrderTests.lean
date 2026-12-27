module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules017To031WithPowersOfCosAndLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Two affine sine powers without order selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The written reduction with just the formula equations and denominator guards. -/
def rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction with
  id := "integration.rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionWithDenominatorConditions"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionWithDenominatorConditions.conditions
      rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionWithDenominatorConditions.body
        rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionWithDenominatorConditions.result
      rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionWithDenominatorConditions, rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction, rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hb : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using he2
    exact hbb0 (by simp [ha, hb])
  have hg2 : d ≠ 0 := by
    intro hd
    have hc : c = 0 := (mul_eq_zero.mp (show b * c = 0 by simpa [hd] using he1)).resolve_left hb
    exact hbc0 (by simp [hc, hd])
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.sin (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => c + d * I.sin (e + f * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = P.pow (a + b * I.sin (e + f * t)) m /
    (a + b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * I.sin (e + f * t)) (n + 1) = P.pow (c + d * I.sin (e + f * t)) n *
    (c + d * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
  generalize P.pow (c + d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + 1) = W3 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W4 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W5 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hz3 : c + d * sn1 = z3 at *
  generalize hw1 : 2 * n + p + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  have hcsq : cs1 ^ 2 = 1 - sn1 ^ 2 := by linear_combination hsc6
  have hab : a = b ∨ a = -b := by
    rcases mul_eq_zero.mp (show (a - b) * (a + b) = 0 by linear_combination he2) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rw [hcsq]
  rcases hab with rfl | ha
  · have hc : c = -d := by
      apply eq_neg_of_add_eq_zero_left
      apply (mul_eq_zero.mp (show a * (c + d) = 0 by linear_combination he1)).resolve_left hb
    rw [hc]
    ring
  · rw [ha] at he1 ⊢
    have hc : c = d := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show b * (c - d) = 0 by linear_combination he1)).resolve_left hb
    rw [hc]
    ring

theorem rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents
  .real :=
  rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
