module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules001To064
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Inverse circular substitutions without splitting the transformed power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Keep the scale in the transformed power to preserve its branch. -/
def rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower : CalculusRule := { rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution with
  id := "integration.rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:7"
  result := .app2 .mul (.app2 .mul (.int (1)) (.pow (.var "c") (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .cos (.var "x"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app2 .mul (.app1 .sin (.var "x")) (.pow (.var "c") (.int (-1)))))) (.var "m")))]
  conditions := [.ne (.var "c") (.int 0)] }

theorem rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (iv : InverseFunctionValueLaws I) (fc : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower.conditions
      rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower.body rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower.result
      rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower.integrals rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower.substs :=
        by
  intro env hcs t hF
  simp [rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower, rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hc := hcs
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2)) hbb (fun x => by ring)
  have hroot := hbbn.2.self_of_nhds
  have hti1 : I.cos (I.fn UnaryOperation.arcsin (c * t)) = I.root (1 + (-(c * t) ^ 2)) 2 := by
    exact (iv.cos_arcsin _ hbb.self_of_nhds).trans (congrArg (fun x => I.root x 2) (by ring))
  have hti2 : I.sin (I.fn UnaryOperation.arcsin (c * t)) = c * t := by
    exact iv.sin_arcsin _ hbb.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (I.fn UnaryOperation.arcsin (c * t)), P.powDefined (a + b * x) n :=
    (((hasDerivAt_id' (I.fn UnaryOperation.arcsin (c * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  let W (y : 𝕜) := d + e * (I.sin (y) * c⁻¹)
  have hw : W (I.fn UnaryOperation.arcsin (c * t)) = d + e * t := by
    dsimp [W]
    rw [hti2]
    field_simp
  have hW : ContinuousAt W (I.fn UnaryOperation.arcsin (c * t)) := by
    exact (((fc.sin (I.fn UnaryOperation.arcsin (c * t))).mul_const _).const_mul e |>.const_add d).continuousAt
  have hu2 := hW.eventually (K.defined_nhds _ _ (hw ▸ hba.self_of_nhds))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => I.fn UnaryOperation.arcsin (c * v)) h1
    (hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c * t) ^ 2)) hbb.self_of_nhds hroot
    (by ring)) ((hasDerivAt_id' t).const_mul _))).const_mul _).congr_deriv ?_
  simp only [hti1]
  dsimp [W] at hw
  rw [hw]
  generalize I.root (1 + -(c * t) ^ 2) 2 = R at hroot ⊢
  field_simp [hroot]

theorem rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower_holds_real : rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower.HoldsForAllExponents .real :=
  rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower_holds_of_laws _ _ PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real
    InverseFunctionValueLaws.real TrigAndExpLaws.real

theorem rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower_holds_complex : rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitPower_holds_of_laws _ _ PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    InverseFunctionValueLaws.complex TrigAndExpLaws.complex

/-- Keep the scale in the transformed power to preserve its branch. -/
def rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower : CalculusRule := { rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution with
  id := "integration.rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:8"
  result := .app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .sin (.var "x"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app2 .mul (.app1 .cos (.var "x")) (.pow (.var "c") (.int (-1)))))) (.var "m")))]
  conditions := [.ne (.var "c") (.int 0)] }

theorem rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (iv : InverseFunctionValueLaws I) (fc : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower.conditions
      rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower.body rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower.result
      rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower.integrals rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower.substs :=
        by
  intro env hcs t hF
  simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower, rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hc := hcs
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2))
    (hbb.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hroot := hbbn.2.self_of_nhds
  have hti1 : I.sin (I.fn UnaryOperation.arccos (c * t)) = I.root (1 + (-(c * t) ^ 2)) 2 := by
    exact (iv.sin_arccos _ hbb.self_of_nhds).trans (congrArg (fun x => I.root x 2) (by ring))
  have hti2 : I.cos (I.fn UnaryOperation.arccos (c * t)) = c * t := by
    exact iv.cos_arccos _ hbb.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (I.fn UnaryOperation.arccos (c * t)), P.powDefined (a + b * x) n :=
    (((hasDerivAt_id' (I.fn UnaryOperation.arccos (c * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  let W (y : 𝕜) := d + e * (I.cos (y) * c⁻¹)
  have hw : W (I.fn UnaryOperation.arccos (c * t)) = d + e * t := by
    dsimp [W]
    rw [hti2]
    field_simp
  have hW : ContinuousAt W (I.fn UnaryOperation.arccos (c * t)) := by
    exact (((fc.cos (I.fn UnaryOperation.arccos (c * t))).mul_const _).const_mul e |>.const_add d).continuousAt
  have hu2 := hW.eventually (K.defined_nhds _ _ (hw ▸ hba.self_of_nhds))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_fun_comp (f := fun v => I.fn UnaryOperation.arccos (c * v)) h1
    (hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c * t) ^ 2)) hbb.self_of_nhds hroot
    (by ring)) ((hasDerivAt_id' t).const_mul _))).const_mul _).fun_neg).congr_deriv ?_
  simp only [hti1]
  dsimp [W] at hw
  rw [hw]
  generalize I.root (1 + -(c * t) ^ 2) 2 = R at hroot ⊢
  field_simp [hroot]

theorem rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower_holds_real : rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower.HoldsForAllExponents .real :=
  rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower_holds_of_laws _ _ PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real
    InverseFunctionValueLaws.real TrigAndExpLaws.real

theorem rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower_holds_complex : rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitPower_holds_of_laws _ _ PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    InverseFunctionValueLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
