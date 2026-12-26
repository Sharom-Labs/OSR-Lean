module

public import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule013QuadraticBinomialPowerTimesLinearInArctanhReduction
public import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction
public import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Functions
import OSR.FractionalPower.InverseFunctions
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_03.Lemmas
import OSR.Rubi.Chapter07.Section07_03_04.StatedRules001To161
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolic
import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Quadratic inverse-tangent recurrences with only their denominator conditions. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions : CalculusRule := { rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate with
  id := "integration.rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:29"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0)] }

theorem rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions.conditions
      rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions.body rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions.result
      rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions, rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hba.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + (-1)) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q /
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W2 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hw1 : 2 * q + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions_holds_real : rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions.HoldsForAllExponents .real :=
  rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions_holds_complex : rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions.HoldsForAllExponents .complex :=
  rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

def rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions : CalculusRule := { rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate with
  id := "integration.rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:31"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0)] }

theorem rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions.conditions
      rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions.body rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions.result
      rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions, rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hba.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v)) hd3.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _)).fun_add
    (h1.const_mul _)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-2)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + (-1)) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q /
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-2)) = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + (-1)) = W3 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W4 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W5 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : 2 * q + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions_holds_real : rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions.HoldsForAllExponents .real :=
  rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions_holds_complex : rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions.HoldsForAllExponents .complex :=
  rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01DenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

def rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01DenominatorConditions : CalculusRule := { rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate with
  id := "integration.rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01DenominatorConditions"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:44"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

theorem rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01DenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01DenominatorConditions.conditions
      rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01DenominatorConditions.body rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01DenominatorConditions.result
      rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01DenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01DenominatorConditions, rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬d + (-(c ^ 2 * d)) * x ^ 2 = 0 ∨ P.powDefined
    (2 * d * (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbd1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * v)⁻¹)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * v)⁻¹))
    hd2.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p / (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p * (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p = W3 at *
  generalize I.fn UnaryOperation.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz5
  grind

theorem rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01DenominatorConditions_holds_real : rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01DenominatorConditions.HoldsForAllExponents .real :=
  rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01DenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01DenominatorConditions_holds_complex : rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01DenominatorConditions.HoldsForAllExponents .complex :=
  rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01DenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end OSR.Rubi
