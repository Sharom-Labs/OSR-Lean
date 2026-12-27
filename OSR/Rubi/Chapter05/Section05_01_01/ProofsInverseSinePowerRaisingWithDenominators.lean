module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_01.ProofsRule003PowerOfLinearInArcsinReduction
public import OSR.Rubi.Chapter05.Section05_01_01.ProofsRule004PowerOfLinearInArccosReduction
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseSinePowerShift

@[expose] public section
noncomputable section

/-! # Power shifts for affine inverse sine and cosine

The inverse-function laws derive the square root and its nonvanishing
from local definedness of the source. An integer shift of the exponent
then preserves the power domain without a selection test on its order.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

def rubi05_01_01Rule003PowerOfLinearInArcsinReductionWithDenominatorConditions : CalculusRule := { rubi05_01_01Rule003PowerOfLinearInArcsinReductionNondegenerate with
  id := "integration.rubi05_01_01Rule003PowerOfLinearInArcsinReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.1 (a+b arcsin(c x))^n:3"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)] }

variable [CharZero 𝕜]

theorem rubi05_01_01Rule003PowerOfLinearInArcsinReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_01Rule003PowerOfLinearInArcsinReductionWithDenominatorConditions.conditions
      rubi05_01_01Rule003PowerOfLinearInArcsinReductionWithDenominatorConditions.body rubi05_01_01Rule003PowerOfLinearInArcsinReductionWithDenominatorConditions.result
      rubi05_01_01Rule003PowerOfLinearInArcsinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_01_01Rule003PowerOfLinearInArcsinReductionWithDenominatorConditions, rubi05_01_01Rule003PowerOfLinearInArcsinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hcs
  obtain ⟨hbar2, hroot, hd1⟩ := inverse_sine_power_shift_data I P K ic .arcsin hba hbb (1)
  simp at hd1
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbas20 := hroot.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne_zero_of_root_ne_zero hbar2.self_of_nhds hbas20
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + -(c ^ 2 * x ^ 2)) 2) (-1) := hroot.mono fun _ h => Or.inl h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbar2.self_of_nhds hbas2u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsin (c * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas20 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arcsin (c * t)) n * (a + b * I.fn UnaryOperation.arcsin (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbar2 hroot hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W2 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z2 at *
  generalize hz2 : a + b * z2 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi05_01_01Rule003PowerOfLinearInArcsinReductionWithDenominatorConditions_holds_real : rubi05_01_01Rule003PowerOfLinearInArcsinReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi05_01_01Rule003PowerOfLinearInArcsinReductionWithDenominatorConditions_holds_of_laws _ _ PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_01Rule003PowerOfLinearInArcsinReductionWithDenominatorConditions_holds_complex : rubi05_01_01Rule003PowerOfLinearInArcsinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_01Rule003PowerOfLinearInArcsinReductionWithDenominatorConditions_holds_of_laws _ _ PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

def rubi05_01_01Rule004PowerOfLinearInArccosReductionWithDenominatorConditions : CalculusRule := { rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate with
  id := "integration.rubi05_01_01Rule004PowerOfLinearInArccosReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.1 (a+b arcsin(c x))^n:4"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi05_01_01Rule004PowerOfLinearInArccosReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_01Rule004PowerOfLinearInArccosReductionWithDenominatorConditions.conditions
      rubi05_01_01Rule004PowerOfLinearInArccosReductionWithDenominatorConditions.body rubi05_01_01Rule004PowerOfLinearInArccosReductionWithDenominatorConditions.result
      rubi05_01_01Rule004PowerOfLinearInArccosReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_01_01Rule004PowerOfLinearInArccosReductionWithDenominatorConditions, rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hcs
  have hD := hba.mono fun x h => (ic.arccos_iff _).1 h
  obtain ⟨hbar2, hroot, hd1⟩ := inverse_sine_power_shift_data I P K ic .arccos hD hbb (1)
  simp at hd1
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbas20 := hroot.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne_zero_of_root_ne_zero hbar2.self_of_nhds hbas20
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + -(c ^ 2 * x ^ 2)) 2) (-1) := hroot.mono fun _ h => Or.inl h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbar2.self_of_nhds hbas2u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas20 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n * (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbar2 hroot hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  generalize hz2 : a + b * z2 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi05_01_01Rule004PowerOfLinearInArccosReductionWithDenominatorConditions_holds_real : rubi05_01_01Rule004PowerOfLinearInArccosReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi05_01_01Rule004PowerOfLinearInArccosReductionWithDenominatorConditions_holds_of_laws _ _ PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_01Rule004PowerOfLinearInArccosReductionWithDenominatorConditions_holds_complex : rubi05_01_01Rule004PowerOfLinearInArccosReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_01Rule004PowerOfLinearInArccosReductionWithDenominatorConditions_holds_of_laws _ _ PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end OSR.Rubi
