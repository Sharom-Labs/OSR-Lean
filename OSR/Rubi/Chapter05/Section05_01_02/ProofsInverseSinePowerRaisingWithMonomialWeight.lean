module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_02.ProofsRule011XPowerTimesPowerOfLinearInArcsinReduction
public import OSR.Rubi.Chapter05.Section05_01_02.ProofsRule012XPowerTimesPowerOfLinearInArccosReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseSinePowerShift

@[expose] public section
noncomputable section

/-! # Integer shifts of inverse sine and cosine powers with a monomial weight -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi05_01_02Rule011XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions : CalculusRule := { rubi05_01_02Rule011XPowerTimesPowerOfLinearInArcsinReductionNondegenerate with
  id := "integration.rubi05_01_02Rule011XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.2 (d x)^m (a+b arcsin(c x))^n:9"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi05_01_02Rule011XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_02Rule011XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions.conditions
      rubi05_01_02Rule011XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions.body rubi05_01_02Rule011XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions.result
      rubi05_01_02Rule011XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_01_02Rule011XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions, rubi05_01_02Rule011XPowerTimesPowerOfLinearInArcsinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hcs
  obtain ⟨hbbr3, hroot, hd1⟩ := inverse_sine_power_shift_data I P K ic .arcsin hbb hbc (1)
  simp at hd1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbs30 := hroot.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds hbbs30
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsin (c * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + -(c ^ 2 * x ^ 2)) 2) (-1) := hroot.mono fun _ h => Or.inl h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsin (c * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c ^ 2 * t ^ 2))) hbb.self_of_nhds
    hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arcsin (c * t)) n * (a + b * I.fn UnaryOperation.arcsin (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbr3 hroot hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W2 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z2 at *
  generalize P.pow t (m + (-1)) = W3 at *
  generalize P.pow t (m + 1) = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi05_01_02Rule011XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions_holds_real : rubi05_01_02Rule011XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi05_01_02Rule011XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions_holds_of_laws _ _ PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_02Rule011XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions_holds_complex : rubi05_01_02Rule011XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_02Rule011XPowerTimesPowerOfLinearInArcsinReductionWithDenominatorConditions_holds_of_laws _ _ PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

def rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions : CalculusRule := { rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate with
  id := "integration.rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.2 (d x)^m (a+b arcsin(c x))^n:10"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions.conditions
      rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions.body rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions.result
      rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions, rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hcs
  have hD := hbb.mono fun x h => (ic.arccos_iff _).1 h
  obtain ⟨hbbr3, hroot, hd1⟩ := inverse_sine_power_shift_data I P K ic .arccos hD hbc (1)
  simp at hd1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbs30 := hroot.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds hbbs30
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + -(c ^ 2 * x ^ 2)) 2) (-1) := hroot.mono fun _ h => Or.inl h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hbb.self_of_nhds
    hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (h1.const_mul _)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n * (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbr3 hroot hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  generalize P.pow t (m + (-1)) = W3 at *
  generalize P.pow t (m + 1) = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions_holds_real : rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions_holds_of_laws _ _ PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions_holds_complex : rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionWithDenominatorConditions_holds_of_laws _ _ PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end OSR.Rubi
