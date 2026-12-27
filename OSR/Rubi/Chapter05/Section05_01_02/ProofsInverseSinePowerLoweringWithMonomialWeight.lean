module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_02.ProofsRule006XPowerTimesPowerOfLinearInArccosReduction
public import OSR.Rubi.Chapter05.Section05_01_02.ProofsRules004To005WithPowersOfX
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseSinePowerShift

@[expose] public section
noncomputable section

/-! # Integer shifts of inverse sine and cosine powers with a monomial weight -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

def rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions : CalculusRule := { rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate with
  id := "integration.rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.2 (d x)^m (a+b arcsin(c x))^n:3"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions.conditions
      rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions.body rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions.result
      rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions, rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hn3 := hcs
  obtain ⟨hbbr3, hroot, hd2⟩ := inverse_sine_power_shift_data I P K ic .arcsin hbb hbc (-1)
  simp at hd2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hn1 := (mul_ne_zero_iff.mp hba0).1
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbs30 := hroot.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + -(c ^ 2 * x ^ 2)) 2) (-1) := hroot.mono fun _ h => Or.inl h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arcsin (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c ^ 2 * t ^ 2))) hbb.self_of_nhds
    hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsin (c * t)) n / (a + b * I.fn UnaryOperation.arcsin (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hroot hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W2 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions_holds_real : rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions_holds_of_laws _ _ PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions_holds_complex : rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_02Rule005XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions_holds_of_laws _ _ PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

def rubi05_01_02Rule006XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions : CalculusRule := { rubi05_01_02Rule006XPowerTimesPowerOfLinearInArccosReductionNondegenerate with
  id := "integration.rubi05_01_02Rule006XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.2 (d x)^m (a+b arcsin(c x))^n:4"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi05_01_02Rule006XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_02Rule006XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions.conditions
      rubi05_01_02Rule006XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions.body rubi05_01_02Rule006XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions.result
      rubi05_01_02Rule006XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_01_02Rule006XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions, rubi05_01_02Rule006XPowerTimesPowerOfLinearInArccosReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hn3 := hcs
  have hD := hbb.mono fun x h => (ic.arccos_iff _).1 h
  obtain ⟨hbbr3, hroot, hd2⟩ := inverse_sine_power_shift_data I P K ic .arccos hD hbc (-1)
  simp at hd2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hn1 := (mul_ne_zero_iff.mp hba0).1
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbs30 := hroot.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + -(c ^ 2 * x ^ 2)) 2) (-1) := hroot.mono fun _ h => Or.inl h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hbb.self_of_nhds
    hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n / (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hroot hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi05_01_02Rule006XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions_holds_real : rubi05_01_02Rule006XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi05_01_02Rule006XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions_holds_of_laws _ _ PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_02Rule006XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions_holds_complex : rubi05_01_02Rule006XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_02Rule006XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions_holds_of_laws _ _ PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

def rubi05_01_02Rule007XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions : CalculusRule := { rubi05_01_02Rule007XPowerTimesPowerOfLinearInArcsinReduction with
  id := "integration.rubi05_01_02Rule007XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.2 (d x)^m (a+b arcsin(c x))^n:5"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi05_01_02Rule007XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_02Rule007XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions.conditions
      rubi05_01_02Rule007XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions.body rubi05_01_02Rule007XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions.result
      rubi05_01_02Rule007XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_01_02Rule007XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions, rubi05_01_02Rule007XPowerTimesPowerOfLinearInArcsinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hbbr3, hroot, hd2⟩ := inverse_sine_power_shift_data I P K ic .arcsin hbb hbc (-1)
  simp at hd2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbs30 := hroot.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := hcs
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + -(c ^ 2 * x ^ 2)) 2) (-1) := hroot.mono fun _ h => Or.inl h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd1.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsin (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c ^ 2 * t ^ 2))) hbb.self_of_nhds
    hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsin (c * t)) n / (a + b * I.fn UnaryOperation.arcsin (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hroot hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W2 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi05_01_02Rule007XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions_holds_real : rubi05_01_02Rule007XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi05_01_02Rule007XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions_holds_of_laws _ _ PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_02Rule007XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions_holds_complex : rubi05_01_02Rule007XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_02Rule007XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions_holds_of_laws _ _ PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

def rubi05_01_02Rule008XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions : CalculusRule := { rubi05_01_02Rule008XPowerTimesPowerOfLinearInArccosReduction with
  id := "integration.rubi05_01_02Rule008XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.2 (d x)^m (a+b arcsin(c x))^n:6"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi05_01_02Rule008XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_02Rule008XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions.conditions
      rubi05_01_02Rule008XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions.body rubi05_01_02Rule008XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions.result
      rubi05_01_02Rule008XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_01_02Rule008XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions, rubi05_01_02Rule008XPowerTimesPowerOfLinearInArccosReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hD := hbb.mono fun x h => (ic.arccos_iff _).1 h
  obtain ⟨hbbr3, hroot, hd2⟩ := inverse_sine_power_shift_data I P K ic .arccos hD hbc (-1)
  simp at hd2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbs30 := hroot.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := hcs
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + -(c ^ 2 * x ^ 2)) 2) (-1) := hroot.mono fun _ h => Or.inl h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd1.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hbb.self_of_nhds
    hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n / (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hroot hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi05_01_02Rule008XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions_holds_real : rubi05_01_02Rule008XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi05_01_02Rule008XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions_holds_of_laws _ _ PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_02Rule008XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions_holds_complex : rubi05_01_02Rule008XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_02Rule008XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions_holds_of_laws _ _ PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end OSR.Rubi
