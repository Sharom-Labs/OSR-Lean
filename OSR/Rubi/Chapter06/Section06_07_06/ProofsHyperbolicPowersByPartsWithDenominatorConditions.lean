module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_06.ProofsRules001To005OfLinearPower
public import OSR.Rubi.Chapter06.Section06_07_06.ProofsRules006To009OfLinearPowerByReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Hyperbolic

@[expose] public section
noncomputable section

/-! # Hyperbolic powers integrated by parts with only their denominator conditions. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyDenominatorConditions : CalculusRule := { rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate with
  id := "integration.rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:1"
  conditions := [.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyDenominatorConditions.conditions
      rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyDenominatorConditions.body rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyDenominatorConditions.result
      rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyDenominatorConditions, rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (a + b * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (a + b * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sinh (a + b * t)) (n + 1) = P.pow (I.fn UnaryOperation.sinh (a + b * t)) n *
    (I.fn UnaryOperation.sinh (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * t)) (n + 1) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * t)) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (a + b * t)
  generalize I.fn UnaryOperation.sinh (a + b * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyDenominatorConditions_holds_real : rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyDenominatorConditions_holds_complex : rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule001LinearPowerTimesSinhPowerTimesCoshReductionListCopyDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyDenominatorConditions : CalculusRule := { rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate with
  id := "integration.rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:2"
  conditions := [.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyDenominatorConditions.conditions
      rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyDenominatorConditions.body rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyDenominatorConditions.result
      rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyDenominatorConditions, rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (a + b * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (a + b * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cosh (a + b * t)) (n + 1) = P.pow (I.fn UnaryOperation.cosh (a + b * t)) n *
    (I.fn UnaryOperation.cosh (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * t)) (n + 1) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * t)) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (a + b * t)
  generalize I.fn UnaryOperation.sinh (a + b * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyDenominatorConditions_holds_real : rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyDenominatorConditions_holds_complex : rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule002LinearPowerTimesSinhTimesCoshPowerReductionListCopyDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionDenominatorConditions : CalculusRule := { rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate with
  id := "integration.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:6"
  conditions := [.eq (.var "p") (.int 1),
    .ne (.app2 .mul (.var "b") (.var "n")) (.int 0)] }

theorem rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionDenominatorConditions.conditions
      rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionDenominatorConditions.body rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionDenominatorConditions.result
      rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionDenominatorConditions, rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  subst he1
  simp only [K.pow_one] at *
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.tanh_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sech (a + b * v)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (Toolkit.hasDerivAt_fieldInterpretation_sech fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 hp1
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow ((I.fn UnaryOperation.cosh (a + b * t))⁻¹) n = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  have hsc2 := fc.hsq (a + b * t)
  generalize I.fn UnaryOperation.sinh (a + b * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W3 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionDenominatorConditions_holds_real : rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionDenominatorConditions_holds_complex : rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionDenominatorConditions : CalculusRule := { rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate with
  id := "integration.rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:7"
  conditions := [.eq (.var "p") (.int 1),
    .ne (.app2 .mul (.var "b") (.var "n")) (.int 0)] }

theorem rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionDenominatorConditions.conditions
      rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionDenominatorConditions.body rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionDenominatorConditions.result
      rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionDenominatorConditions, rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  subst he1
  simp only [K.pow_one] at *
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.coth_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.csch (a + b * v)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (Toolkit.hasDerivAt_fieldInterpretation_csch fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 hp1
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow ((I.fn UnaryOperation.sinh (a + b * t))⁻¹) n = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  have hsc2 := fc.hsq (a + b * t)
  generalize I.fn UnaryOperation.sinh (a + b * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W3 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionDenominatorConditions_holds_real : rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionDenominatorConditions_holds_complex : rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
