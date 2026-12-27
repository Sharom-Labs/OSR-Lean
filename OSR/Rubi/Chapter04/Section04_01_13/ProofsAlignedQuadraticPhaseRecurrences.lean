module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_13.ProofsRule013LinearPowerTimesSinOfQuadraticReduction
public import OSR.Rubi.Chapter04.Section04_01_13.ProofsRule014LinearPowerTimesCosOfQuadraticReduction
public import OSR.Rubi.Chapter04.Section04_01_13.ProofsRule015LinearPowerTimesSinOfQuadraticReduction
public import OSR.Rubi.Chapter04.Section04_01_13.ProofsRule016LinearPowerTimesCosOfQuadraticReduction
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Aligned affine-weight recurrences for sine and cosine of a quadratic phase -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The printed recurrence with only its formula conditions. -/
def rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerateDenominatorConditions : CalculusRule := { rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate with
  id := "integration.rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerateDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:13"
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)] }

theorem rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerateDenominatorConditions.conditions
      rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerateDenominatorConditions.body rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerateDenominatorConditions.result
      rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerateDenominatorConditions, rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.cos _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerateDenominatorConditions_holds_real : rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerateDenominatorConditions_holds_complex : rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_13Rule013LinearPowerTimesSinOfQuadraticReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- The printed recurrence with only its formula conditions. -/
def rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerateDenominatorConditions : CalculusRule := { rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate with
  id := "integration.rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerateDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:14"
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)] }

theorem rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerateDenominatorConditions.conditions
      rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerateDenominatorConditions.body rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerateDenominatorConditions.result
      rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerateDenominatorConditions, rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.sin _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerateDenominatorConditions_holds_real : rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerateDenominatorConditions_holds_complex : rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_13Rule014LinearPowerTimesCosOfQuadraticReductionListCopyNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- The printed recurrence with only its formula conditions. -/
def rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerateDenominatorConditions : CalculusRule := { rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate with
  id := "integration.rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerateDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:15"
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)] }

theorem rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerateDenominatorConditions.conditions
      rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerateDenominatorConditions.body rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerateDenominatorConditions.result
      rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerateDenominatorConditions, rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hn3⟩ := hcs
  have hn4 : e ^ 2 ≠ 0 := pow_ne_zero _ hn3.1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.sin _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerateDenominatorConditions_holds_real : rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerateDenominatorConditions_holds_complex : rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_13Rule015LinearPowerTimesSinOfQuadraticReductionListCopyNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- The printed recurrence with only its formula conditions. -/
def rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerateDenominatorConditions : CalculusRule := { rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate with
  id := "integration.rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerateDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:16"
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)] }

theorem rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerateDenominatorConditions.conditions
      rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerateDenominatorConditions.body rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerateDenominatorConditions.result
      rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerateDenominatorConditions, rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hn3⟩ := hcs
  have hn4 : e ^ 2 ≠ 0 := pow_ne_zero _ hn3.1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.cos _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerateDenominatorConditions_holds_real : rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerateDenominatorConditions_holds_complex : rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_13Rule016LinearPowerTimesCosOfQuadraticReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
