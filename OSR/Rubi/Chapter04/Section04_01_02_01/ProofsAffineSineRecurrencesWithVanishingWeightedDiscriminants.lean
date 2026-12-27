module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule017PowerOfLinearInSinTimesLinearInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule050TwoPowersOfLinearInSinReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Affine sine recurrences with vanishing weighted discriminants -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The written recurrence with only the formula conditions. -/
def rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))))) (.int 0)] }

theorem rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.conditions
      rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.body
      rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions, rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn2, hg1, hn3, hn4, hq⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_

  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : 2 * m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  rw [show cs ^ 2 = 1 - sn ^ 2 by linear_combination hsc]
  have h : (a ^ 2 - b ^ 2) * (m * (b * c - a * d)) = 0 := by
    rcases hq with h | h | h
    · linear_combination m * (b * c - a * d) * h
    · simp [h]
    · linear_combination (a ^ 2 - b ^ 2) * m * h
  linear_combination -U * h

theorem rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- The written recurrence with only the formula conditions. -/
def rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.var "d") (.var "b"))) (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.pow (.var "c") (.int 2)) (.var "m"))) (.int 0)] }

theorem rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionWithDenominatorConditions.conditions
      rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionWithDenominatorConditions.body
      rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionWithDenominatorConditions, rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn2, hg1, hn3, hn4, hq0, hq1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul ((hs.const_mul _).const_add _)).mul_const
    _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : 2 * m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  rw [show cs ^ 2 = 1 - sn ^ 2 by linear_combination hsc]
  have h0 : (a ^ 2 - b ^ 2) * d = 0 := by
    rcases hq0 with h | h | h
    · linear_combination d * h
    · simp [h]
    · exact (hg1 h).elim
  have h1w : (a ^ 2 - b ^ 2) * c ^ 2 * m = 0 := by
    rcases hq1 with h | h | h
    · linear_combination c ^ 2 * m * h
    · simp [h]
    · simp [h]
  linear_combination U * ((m - 1) * a * (c + d * sn) - b * c * (m + 1) * sn - b * d * sn ^ 2) * h0 - U * b * h1w

theorem rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- The written recurrence with only the formula conditions. -/
def rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.var "n")) (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.var "d") (.var "m"))) (.int 0)] }

theorem rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionWithDenominatorConditions.conditions
      rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionWithDenominatorConditions.body
      rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionWithDenominatorConditions, rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hg1, hn3, hn4, hq⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2m.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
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
  generalize hw3 : m + n = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  rw [show cs ^ 2 = 1 - sn ^ 2 by linear_combination hsc]
  have h : (a ^ 2 - b ^ 2) * d * m = 0 := by
    rcases hq with h | h | h
    · linear_combination d * m * h
    · simp [h]
    · simp [h]
  linear_combination U * V * (c + d * sn) * h

theorem rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end OSR.Rubi
