module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_01_01.StatedRules001To006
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

def rubi05_01_01Rule001PowerOfLinearInArcsinReductionWithoutSelectionConditions : CalculusRule := { rubi05_01_01Rule001PowerOfLinearInArcsinReduction with
  id := "integration.rubi05_01_01Rule001PowerOfLinearInArcsinReductionWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.1 (a+b arcsin(c x))^n:1"
  conditions := [] }

theorem rubi05_01_01Rule001PowerOfLinearInArcsinReductionWithoutSelectionConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_01Rule001PowerOfLinearInArcsinReductionWithoutSelectionConditions.conditions
      rubi05_01_01Rule001PowerOfLinearInArcsinReductionWithoutSelectionConditions.body rubi05_01_01Rule001PowerOfLinearInArcsinReductionWithoutSelectionConditions.result
      rubi05_01_01Rule001PowerOfLinearInArcsinReductionWithoutSelectionConditions.integrals := by
  intro env _ t hF
  simp [rubi05_01_01Rule001PowerOfLinearInArcsinReductionWithoutSelectionConditions, rubi05_01_01Rule001PowerOfLinearInArcsinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hbar2, hroot, hd1⟩ := inverse_sine_power_shift_data I P K ic .arcsin hba hbb (-1)
  simp at hd1
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbas20 := hroot.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + -(c ^ 2 * x ^ 2)) 2) (-1) := hroot.mono fun _ h => Or.inl h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arcsin (c * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas20 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsin (c * t)) n / (a + b * I.fn UnaryOperation.arcsin (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbar2 hroot hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W2 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z2 at *
  generalize hz2 : a + b * z2 = z2 at *
  field_simp
  subst hz2
  grind

theorem rubi05_01_01Rule001PowerOfLinearInArcsinReductionWithoutSelectionConditions_holds_real : rubi05_01_01Rule001PowerOfLinearInArcsinReductionWithoutSelectionConditions.HoldsForAllExponents .real :=
  rubi05_01_01Rule001PowerOfLinearInArcsinReductionWithoutSelectionConditions_holds_of_laws _ _ PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_01Rule001PowerOfLinearInArcsinReductionWithoutSelectionConditions_holds_complex : rubi05_01_01Rule001PowerOfLinearInArcsinReductionWithoutSelectionConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_01Rule001PowerOfLinearInArcsinReductionWithoutSelectionConditions_holds_of_laws _ _ PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

def rubi05_01_01Rule002PowerOfLinearInArccosReductionWithoutSelectionConditions : CalculusRule := { rubi05_01_01Rule002PowerOfLinearInArccosReduction with
  id := "integration.rubi05_01_01Rule002PowerOfLinearInArccosReductionWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.1 (a+b arcsin(c x))^n:2"
  conditions := [] }

theorem rubi05_01_01Rule002PowerOfLinearInArccosReductionWithoutSelectionConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_01Rule002PowerOfLinearInArccosReductionWithoutSelectionConditions.conditions
      rubi05_01_01Rule002PowerOfLinearInArccosReductionWithoutSelectionConditions.body rubi05_01_01Rule002PowerOfLinearInArccosReductionWithoutSelectionConditions.result
      rubi05_01_01Rule002PowerOfLinearInArccosReductionWithoutSelectionConditions.integrals := by
  intro env _ t hF
  simp [rubi05_01_01Rule002PowerOfLinearInArccosReductionWithoutSelectionConditions, rubi05_01_01Rule002PowerOfLinearInArccosReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hD := hba.mono fun x h => (ic.arccos_iff _).1 h
  obtain ⟨hbar2, hroot, hd1⟩ := inverse_sine_power_shift_data I P K ic .arccos hD hbb (-1)
  simp at hd1
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbas20 := hroot.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + -(c ^ 2 * x ^ 2)) 2) (-1) := hroot.mono fun _ h => Or.inl h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas20 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n / (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbar2 hroot hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  generalize hz2 : a + b * z2 = z2 at *
  field_simp
  subst hz2
  grind

theorem rubi05_01_01Rule002PowerOfLinearInArccosReductionWithoutSelectionConditions_holds_real : rubi05_01_01Rule002PowerOfLinearInArccosReductionWithoutSelectionConditions.HoldsForAllExponents .real :=
  rubi05_01_01Rule002PowerOfLinearInArccosReductionWithoutSelectionConditions_holds_of_laws _ _ PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_01Rule002PowerOfLinearInArccosReductionWithoutSelectionConditions_holds_complex : rubi05_01_01Rule002PowerOfLinearInArccosReductionWithoutSelectionConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_01Rule002PowerOfLinearInArccosReductionWithoutSelectionConditions_holds_of_laws _ _ PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end OSR.Rubi
