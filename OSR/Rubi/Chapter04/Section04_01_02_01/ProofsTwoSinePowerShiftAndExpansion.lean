module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule029TwoPowersOfLinearInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules064To066OfPowersOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules091To092OfTwoPowersOfLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! Two affine powers in sine, with the domains of the written formulas. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 29: retain only the conditions needed by the written formula. -/
def rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)] }

theorem rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionWithWrittenDivisors.conditions
      rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionWithWrittenDivisors.body
      rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionWithWrittenDivisors.result rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionWithWrittenDivisors, rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn3, hn4, hn5, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1n.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : n + 1 = w3 at *
  generalize hw4 : b * c + a * d = w4 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hw4 hz1 hz2
    clear hn3 hn4 hn5 hn6 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hw4 hz1 hz2
    clear hn3 hn4 hn5 hn6 hb10 hb20
    grind

theorem rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_real : rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- 64: retain only the conditions needed by the written formula. -/
def rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionWithWrittenDivisors.conditions
      rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionWithWrittenDivisors.body
        rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionWithWrittenDivisors.result
      rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionWithWrittenDivisors, rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate, rubi04_01_02_01Rule064TwoPowersOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn2, hn4, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.sin (e + f * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => c + d * I.sin (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * I.sin (e + f * t)) (n + (-1)) = P.pow (c + d * I.sin (e + f * t)) n /
    (c + d * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (c + d * I.sin (e + f * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W2 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W3 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 = z1 at *
  generalize hz2 : c + d * sn1 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : m + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  grind

theorem rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_real : rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents
  .real :=
  rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 92: retain only the conditions needed by the written formula. -/
def rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithWrittenDivisors : CalculusRule := { rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate with
  id := "integration.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithWrittenDivisors"
  conditions := [.ne (.var "d") (.int 0)] }

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithWrittenDivisors.conditions
      rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithWrittenDivisors.body
      rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithWrittenDivisors.result rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithWrittenDivisors, rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hn2 : d ≠ 0 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn2 hb10 hb20
  grind

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithWrittenDivisors_holds_real : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithWrittenDivisors_holds_complex : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 92: retain only the conditions needed by the written formula. -/
def rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivisionWithWrittenDivisors : CalculusRule := { rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision with
  id := "integration.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivisionWithWrittenDivisors"
  conditions := [.ne (.var "d") (.int 0)] }

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivisionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivisionWithWrittenDivisors.conditions
      rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivisionWithWrittenDivisors.body rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivisionWithWrittenDivisors.result
      rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivisionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivisionWithWrittenDivisors, rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision, Toolkit.productOfLinearInSinePowers, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX,
    Toolkit.exponentPlusOne, Toolkit.exponentMinusOne, Toolkit.linearRemainderCombinationOfIntegrals,
    Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.linearExpression, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hn2 : d ≠ 0 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.sin (e + f * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = P.pow (a + b * I.sin (e + f * t)) m /
    (a + b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (c + d * I.sin (e + f * t)) (n + 1) = P.pow (c + d * I.sin (e + f * t)) n *
    (c + d * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
  generalize P.pow (c + d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 = z1 at *
  generalize hz2 : c + d * sn1 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivisionWithWrittenDivisors_holds_real : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivisionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivisionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivisionWithWrittenDivisors_holds_complex : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivisionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivisionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi
