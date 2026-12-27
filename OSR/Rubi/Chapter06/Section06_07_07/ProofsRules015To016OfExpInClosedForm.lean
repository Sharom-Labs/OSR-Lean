module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Hyperbolic
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi677r15` with the condition `e ≠ 0`. -/
def rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate : CalculusRule :=
  { rubi06_07_07Rule015ExpTimesSechPowerClosedForm with
    id := rubi06_07_07Rule015ExpTimesSechPowerClosedForm.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0),
    .ne (.var "n") (.int 1),
    .ne (.var "n") (.int 2)] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.7 #15: closed form. -/
theorem rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate.conditions
      rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate.body
        rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate, rubi06_07_07Rule015ExpTimesSechPowerClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hlf1, he1⟩, hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sech_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sech (d + e * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sech (d + e * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sech (d + e * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_sech fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sech (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_sech fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sech (d + e * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.sech (d + e * t)) n /
    (I.fn UnaryOperation.sech (d + e * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (I.fn UnaryOperation.sech (d + e * t)) (n + (-1)) = P.pow (I.fn UnaryOperation.sech (d + e * t)) n /
    (I.fn UnaryOperation.sech (d + e * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 hp1 hp2
  simp only [fc.sech_eq] at *
  generalize P.pow ((I.fn UnaryOperation.cosh (d + e * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow ((I.fn UnaryOperation.cosh (d + e * t))⁻¹) (n + (-1)) = W2 at *
  generalize P.pow ((I.fn UnaryOperation.cosh (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  have hbc_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + -1 = w1 at *
  generalize hw2 : n + -2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate_holds_real : rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate.HoldsForAllExponents
  .real :=
  rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate_holds_off_all_cuts : rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

theorem rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate_holds_complex : rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate.HoldsForAllExponents
  .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi677r16` with the condition `e ≠ 0`. -/
def rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate : CalculusRule :=
  { rubi06_07_07Rule016ExpTimesCschPowerClosedForm with
    id := rubi06_07_07Rule016ExpTimesCschPowerClosedForm.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0),
    .ne (.var "n") (.int 1),
    .ne (.var "n") (.int 2)] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.7 #16: closed form. -/
theorem rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate.conditions
      rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate.body
        rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate, rubi06_07_07Rule016ExpTimesCschPowerClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hlf1, he1⟩, hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.csch_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csch (d + e * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csch (d + e * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.csch (d + e * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_csch fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.csch (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_csch fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.csch (d + e * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.csch (d + e * t)) n /
    (I.fn UnaryOperation.csch (d + e * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (I.fn UnaryOperation.csch (d + e * t)) (n + (-1)) = P.pow (I.fn UnaryOperation.csch (d + e * t)) n /
    (I.fn UnaryOperation.csch (d + e * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 hp1 hp2
  simp only [fc.csch_eq] at *
  generalize P.pow ((I.fn UnaryOperation.sinh (d + e * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow ((I.fn UnaryOperation.sinh (d + e * t))⁻¹) (n + (-1)) = W2 at *
  generalize P.pow ((I.fn UnaryOperation.sinh (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  have hbc_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + -1 = w1 at *
  generalize hw2 : n + -2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate_holds_real : rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate.HoldsForAllExponents
  .real :=
  rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate_holds_off_all_cuts : rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

theorem rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate_holds_complex : rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate.HoldsForAllExponents
  .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_07_07Rule015ExpTimesSechPowerClosedForm_holds_complex : rubi06_07_07Rule015ExpTimesSechPowerClosedForm.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate) rfl []
    (by simp [rubi06_07_07Rule015ExpTimesSechPowerClosedForm, rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate]) (by simp)
    rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi06_07_07Rule015ExpTimesSechPowerClosedForm_holds_real : rubi06_07_07Rule015ExpTimesSechPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate) rfl []
    (by simp [rubi06_07_07Rule015ExpTimesSechPowerClosedForm, rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate]) (by simp)
    rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi06_07_07Rule016ExpTimesCschPowerClosedForm_holds_complex : rubi06_07_07Rule016ExpTimesCschPowerClosedForm.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate) rfl []
    (by simp [rubi06_07_07Rule016ExpTimesCschPowerClosedForm, rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate]) (by simp)
    rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi06_07_07Rule016ExpTimesCschPowerClosedForm_holds_real : rubi06_07_07Rule016ExpTimesCschPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate) rfl []
    (by simp [rubi06_07_07Rule016ExpTimesCschPowerClosedForm, rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate]) (by simp)
    rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate_holds_real.off_all_cuts_real
