module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_02.StatedRules003To016
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Inverse circular substitutions without splitting the transformed power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Keep the scale in the transformed power to preserve its branch. -/
def rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower : CalculusRule := { rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitution with
  id := "integration.rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.2 (d x)^m (a+b arcsin(c x))^n:11"
  result := .app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1))))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.pow (.var "c") (.int (-1)))) (.var "m"))) (.app1 .cos (.app2 .add (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1))))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))))]
  conditions := [.ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

theorem rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (iv : InverseFunctionValueLaws I) (fc : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower.conditions
      rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower.body rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower.result
      rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower.integrals rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower.substs := by
  intro env hcs t hF
  simp [rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower, rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hb, hc⟩ := hcs
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2)) hbb (fun x => by ring)
  have hroot := hbbn.2.self_of_nhds
  have hti1 : I.sin (-(a * b⁻¹) + (a + b * I.fn UnaryOperation.arcsin (c * t)) * b⁻¹) = c * t := by
    rw [show -(a * b⁻¹) + (a + b * I.fn UnaryOperation.arcsin (c * t)) * b⁻¹ = I.fn UnaryOperation.arcsin (c * t) by
      grind]
    exact iv.sin_arcsin _ hbb.self_of_nhds
  have hti2 : I.cos (-(a * b⁻¹) + (a + b * I.fn UnaryOperation.arcsin (c * t)) * b⁻¹) = I.root
    (1 + (-(c * t) ^ 2)) 2 := by
    rw [show -(a * b⁻¹) + (a + b * I.fn UnaryOperation.arcsin (c * t)) * b⁻¹ = I.fn UnaryOperation.arcsin (c * t) by
      grind]
    exact (iv.cos_arcsin _ hbb.self_of_nhds).trans (congrArg (fun x => I.root x 2) (by ring))
  have hu1 : ∀ᶠ x in 𝓝 (a + b * I.fn UnaryOperation.arcsin (c * t)), P.powDefined x n :=
    K.defined_nhds _ _ hbc.self_of_nhds
  let W (y : 𝕜) := I.sin (-(a * b⁻¹) + y * b⁻¹) * c⁻¹
  have hw : W (a + b * I.fn UnaryOperation.arcsin (c * t)) = t := by
    dsimp [W]
    rw [hti1]
    field_simp
  have hW : ContinuousAt W (a + b * I.fn UnaryOperation.arcsin (c * t)) := by
    exact ((hasDerivAt_fun_comp (f := fun y : 𝕜 => -(a * b⁻¹) + y * b⁻¹) (fc.sin _)
      (((hasDerivAt_id' (a + b * I.fn UnaryOperation.arcsin (c * t))).mul_const _).const_add _)).mul_const _).continuousAt
  have hu2 := hW.eventually (K.defined_nhds _ _ (hw ▸ hba.self_of_nhds))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => a + b * I.fn UnaryOperation.arcsin (c * v)) h1
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c * t) ^ 2)) hbb.self_of_nhds hroot
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).const_mul
    _).congr_deriv ?_
  simp only [hti2]
  dsimp [W] at hw
  rw [hw]
  generalize I.root (1 + -(c * t) ^ 2) 2 = R at hroot ⊢
  field_simp [hroot]

theorem rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower_holds_real : rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower.HoldsForAllExponents .real :=
  rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower_holds_of_laws _ _ PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real
    InverseFunctionValueLaws.real TrigAndExpLaws.real

theorem rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower_holds_complex : rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower_holds_of_laws _ _ PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    InverseFunctionValueLaws.complex TrigAndExpLaws.complex

/-- Keep the scale in the transformed power to preserve its branch. -/
def rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower : CalculusRule := { rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitution with
  id := "integration.rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.2 (d x)^m (a+b arcsin(c x))^n:12"
  result := .app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .mul (.app1 .cos (.app2 .add (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1))))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.pow (.var "c") (.int (-1)))) (.var "m"))) (.app1 .sin (.app2 .add (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1))))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))))]
  conditions := [.ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

theorem rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (iv : InverseFunctionValueLaws I) (fc : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower.conditions
      rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower.body rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower.result
      rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower.integrals rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower.substs := by
  intro env hcs t hF
  simp [rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower, rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hb, hc⟩ := hcs
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2))
    (hbb.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hroot := hbbn.2.self_of_nhds
  have hti1 : I.cos (-(a * b⁻¹) + (a + b * I.fn UnaryOperation.arccos (c * t)) * b⁻¹) = c * t := by
    rw [show -(a * b⁻¹) + (a + b * I.fn UnaryOperation.arccos (c * t)) * b⁻¹ = I.fn UnaryOperation.arccos (c * t) by
      grind]
    exact iv.cos_arccos _ hbb.self_of_nhds
  have hti2 : I.sin (-(a * b⁻¹) + (a + b * I.fn UnaryOperation.arccos (c * t)) * b⁻¹) = I.root
    (1 + (-(c * t) ^ 2)) 2 := by
    rw [show -(a * b⁻¹) + (a + b * I.fn UnaryOperation.arccos (c * t)) * b⁻¹ = I.fn UnaryOperation.arccos (c * t) by
      grind]
    exact (iv.sin_arccos _ hbb.self_of_nhds).trans (congrArg (fun x => I.root x 2) (by ring))
  have hu1 : ∀ᶠ x in 𝓝 (a + b * I.fn UnaryOperation.arccos (c * t)), P.powDefined x n :=
    K.defined_nhds _ _ hbc.self_of_nhds
  let W (y : 𝕜) := I.cos (-(a * b⁻¹) + y * b⁻¹) * c⁻¹
  have hw : W (a + b * I.fn UnaryOperation.arccos (c * t)) = t := by
    dsimp [W]
    rw [hti1]
    field_simp
  have hW : ContinuousAt W (a + b * I.fn UnaryOperation.arccos (c * t)) := by
    exact ((hasDerivAt_fun_comp (f := fun y : 𝕜 => -(a * b⁻¹) + y * b⁻¹) (fc.cos _)
      (((hasDerivAt_id' (a + b * I.fn UnaryOperation.arccos (c * t))).mul_const _).const_add _)).mul_const _).continuousAt
  have hu2 := hW.eventually (K.defined_nhds _ _ (hw ▸ hba.self_of_nhds))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_fun_comp (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) h1
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c * t) ^ 2)) hbb.self_of_nhds hroot
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).const_mul
    _).fun_neg).congr_deriv ?_
  simp only [hti2]
  dsimp [W] at hw
  rw [hw]
  generalize I.root (1 + -(c * t) ^ 2) 2 = R at hroot ⊢
  field_simp [hroot]

theorem rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower_holds_real : rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower.HoldsForAllExponents .real :=
  rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower_holds_of_laws _ _ PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real
    InverseFunctionValueLaws.real TrigAndExpLaws.real

theorem rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower_holds_complex : rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower_holds_of_laws _ _ PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    InverseFunctionValueLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
