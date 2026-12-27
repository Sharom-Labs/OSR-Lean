module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.ProofsRule029SinPowerOverLinearInCosAndSinReduction
public import OSR.Rubi.Chapter04.Section04_01_05.ProofsRule030CosPowerOverLinearInCosAndSinReduction
public import OSR.Rubi.Chapter04.Section04_01_05.ProofsRule033SinPowerOverLinearInCosAndSinReduction
public import OSR.Rubi.Chapter04.Section04_01_05.ProofsRule034CosPowerOverLinearInCosAndSinReduction
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- #29: keep only the denominators of the written formula. -/
def rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate with
    id := "integration.rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors"
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)] }

theorem rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors.conditions
      rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors.body rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors.result
      rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => I.sin (c + d * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).const_mul _).mul_const _).fun_neg).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (c + d * t)) (m + (-1)) = P.pow (I.sin (c + d * t)) m /
    (I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (I.sin (c + d * t)) (m + (-2)) = P.pow (I.sin (c + d * t)) m /
    (I.sin (c + d * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (I.sin (c + d * t)) (m + (-1)) = W1 at *
  generalize P.pow (I.sin (c + d * t)) (m + (-2)) = W2 at *
  generalize P.pow (I.sin (c + d * t)) m = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : m + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind


theorem rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_real : rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_complex : rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_05Rule029SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- #30: keep only the denominators of the written formula. -/
def rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate with
    id := "integration.rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors"
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)] }

theorem rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors.conditions
      rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors.body rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors.result
      rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => I.cos (c + d * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).const_mul _).mul_const _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv
    ?_
  have hp1 : P.pow (I.cos (c + d * t)) (m + (-1)) = P.pow (I.cos (c + d * t)) m /
    (I.cos (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (I.cos (c + d * t)) (m + (-2)) = P.pow (I.cos (c + d * t)) m /
    (I.cos (c + d * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (I.cos (c + d * t)) (m + (-1)) = W1 at *
  generalize P.pow (I.cos (c + d * t)) (m + (-2)) = W2 at *
  generalize P.pow (I.cos (c + d * t)) m = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : m + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind


theorem rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_real : rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_complex : rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_05Rule030CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- #33: keep only the denominators of the written formula. -/
def rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate with
    id := "integration.rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors"
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)] }

theorem rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors.conditions
      rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors.body rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors.result
      rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => I.sin (c + d * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (c + d * t)) (m + 1) = P.pow (I.sin (c + d * t)) m * (I.sin (c + d * t))
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.sin (c + d * t)) (m + 2) = P.pow (I.sin (c + d * t)) m * (I.sin (c + d * t))
    ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (I.sin (c + d * t)) (m + 1) = W1 at *
  generalize P.pow (I.sin (c + d * t)) (m + 2) = W2 at *
  generalize P.pow (I.sin (c + d * t)) m = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind


theorem rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_real : rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_complex : rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_05Rule033SinPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- #34: keep only the denominators of the written formula. -/
def rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate with
    id := "integration.rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors"
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)] }

theorem rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors.conditions
      rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors.body rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors.result
      rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => I.cos (c + d * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add ((h1.const_mul _).fun_neg)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (c + d * t)) (m + 1) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.cos (c + d * t)) (m + 2) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (I.cos (c + d * t)) (m + 1) = W1 at *
  generalize P.pow (I.cos (c + d * t)) (m + 2) = W2 at *
  generalize P.pow (I.cos (c + d * t)) m = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind


theorem rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_real : rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_complex : rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


end OSR.Rubi
