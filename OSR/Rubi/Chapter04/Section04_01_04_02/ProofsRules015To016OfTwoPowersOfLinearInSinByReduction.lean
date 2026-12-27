module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules015To029WithPowersOfLinearInSin
public import OSR.Toolkit.IntegerExponents
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules001To014WithPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules030To042WithPowersOfQuadraticInCosOrSin
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting
  _root_.OSR.Rubi.rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting
  _root_.OSR.Rubi.rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.4.2 #15: raising `n` by 1. -/
theorem rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.conditions
      rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.body
      rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.result rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  revert trig
  casesm* _ ∧ _
  intro trig
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  have q1 : m * (c ^ 2 * C + -(B * c * d) + A * d ^ 2) * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : n + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  linear_combination (-U*V*b*(A*d^2 - B*c*d + C*c^2)*(a*d*n + a*d + b*c*m + b*d*m*sn + b*d*n*sn +
    b*d*sn)) * hsc + (U*V*(c + d*sn)) * q1

theorem rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real : rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_off_all_cuts : rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.HoldsOffAllCuts .complex :=
  rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_complex : rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_off_all_cuts

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.1.4.2 #15 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.conditions rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.body rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.result rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.integrals) :
    ReductionHolds I "x" (rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.conditions ++ []) rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.body rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.result
      rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction] at hc h0
  clear hF h
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = derivativeExpr, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have z0 := T.eventually_add_mul_sin_linear_ne_zero a e (b := b) (by assumption) (f := f) (by assumption) t
  have z1 := T.eventually_add_mul_sin_linear_ne_zero c e (b := derivativeExpr) (by assumption) (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0, z1]

theorem rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real_integer_exponents : rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.Holds .real :=
  rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real

theorem rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_complex_integer_exponents : rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.Holds .complex :=
  rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_off_all_cuts

end

/-- 4.1.4.2 #16: raising `n` by 1. -/
theorem rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.conditions
      rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.body
      rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.result rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  revert trig
  casesm* _ ∧ _
  intro trig
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  have q1 : m * A * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  have q2 : m * c * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : n + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  linear_combination (-U*V*b*(A*d^2 + C*c^2)*(a*d*n + a*d + b*c*m + b*d*m*sn + b*d*n*sn +
    b*d*sn)) * hsc + (U*V*d^2*(c + d*sn)) * q1 + (C*U*V*c*(c + d*sn)) * q2

theorem rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real : rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_off_all_cuts : rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.HoldsOffAllCuts .complex :=
  rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_complex : rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_off_all_cuts

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.1.4.2 #16 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.conditions rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.body rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.result rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.integrals) :
    ReductionHolds I "x" (rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.conditions ++ []) rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.body rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.result
      rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction] at hc h0
  clear hF h
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = derivativeExpr, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have z0 := T.eventually_add_mul_sin_linear_ne_zero a e (b := b) (by assumption) (f := f) (by assumption) t
  have z1 := T.eventually_add_mul_sin_linear_ne_zero c e (b := derivativeExpr) (by assumption) (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0, z1]

theorem rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real_integer_exponents : rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.Holds .real :=
  rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real

theorem rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_complex_integer_exponents : rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.Holds .complex :=
  rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_off_all_cuts

end

end

end OSR.Rubi
