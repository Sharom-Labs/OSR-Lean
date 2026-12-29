module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules003To022OfPowersOfSinOrCosOfBinomialInLinear
import OSR.FractionalPower.Functions
import OSR.FractionalPower.WithExt
import OSR.Toolkit.PowerSubstitution
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Affine reciprocal substitutions at every order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Reciprocal substitution transports the phase without an integer-order restriction. -/
private theorem affine_reciprocal_trig_substitution (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (K : PowerDerivativeLaws I P) (J : InverseAndHalfIntegerPowerLaws I P)
    {T : 𝕜 → 𝕜} (hT : Continuous T) {a b c d e f n p t : 𝕜}
    (hf : f ≠ 0) (hn : ∀ᶠ x in 𝓝 t, P.powDefined (e + f*x) n)
    (hW : P.powDefined (a + b*T (c + d*P.pow (e+f*t) n)) p) :
    let u := fun x => (e + f*x)⁻¹
    let g := fun y => a + b*T (c + d*P.pow y (-n))
    (∀ᶠ y in 𝓝 (u t), P.powDefined y (-n) ∧ P.powDefined (g y) p ∧ y^2 ≠ 0) ∧
    ∀ F : 𝕜 → 𝕜, HasDerivAt F (P.pow (g (u t)) p * (u t ^ 2)⁻¹) (u t) →
      HasDerivAt (fun x => -f⁻¹ * F (u x)) (P.pow (a + b*T (c + d*P.pow (e+f*t) n)) p) t := by
  dsimp only
  have hx := K.ne_zero _ _ hn.self_of_nhds
  obtain ⟨hInv, eInv⟩ := J.inv _ _ hn.self_of_nhds
  have hφ := K.hasDerivAt_pow_div hInv
  have hG : ContinuousAt (fun y => a + b*T (c + d*P.pow y (-n))) (e+f*t)⁻¹ :=
    continuousAt_const.add (continuousAt_const.mul (hT.continuousAt.comp
      (continuousAt_const.add (continuousAt_const.mul hφ.continuousAt))))
  have hg : ∀ᶠ y in 𝓝 ((e+f*t)⁻¹), P.powDefined (a+b*T (c+d*P.pow y (-n))) p := by
    rw [← eInv] at hW
    exact hG.eventually (K.defined_nhds _ _ hW)
  refine ⟨(K.defined_nhds _ _ hInv).and (hg.and
    ((eventually_ne_nhds (inv_ne_zero hx)).mono fun y hy => pow_ne_zero 2 hy)), ?_⟩
  · intro F hF
    have hU := (((hasDerivAt_id' t).const_mul f).const_add e).inv hx
    refine ((hF.comp t hU).const_mul (-f⁻¹)).congr_deriv ?_
    rw [eInv]
    field_simp

/-- The affine reciprocal needs only the written slope divisor. -/
def rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionAtAnyOrder : CalculusRule := { rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitution with
  id := "integration.rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionAtAnyOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:9"
  conditions := [.ne (.var "f") (.int 0)] }

private theorem rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionAtAnyOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (K : PowerDerivativeLaws I P) (J : InverseAndHalfIntegerPowerLaws I P) (C : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionAtAnyOrder.conditions rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionAtAnyOrder.body rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionAtAnyOrder.result rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionAtAnyOrder.integrals rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionAtAnyOrder.substs := by
  intro env hcs t hF
  simp [rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionAtAnyOrder, rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p at *
  obtain ⟨dF, dW⟩ := hF
  have hf : f ≠ 0 := hcs
  obtain ⟨hR, hD⟩ := affine_reciprocal_trig_substitution I P K J (T := I.sin)
    (continuous_iff_continuousAt.2 fun z => (C.sin z).continuousAt) hf dF dW.self_of_nhds
  obtain ⟨hN, hr⟩ := eventually_and.1 hR
  obtain ⟨hP, h2⟩ := eventually_and.1 hr
  refine ⟨⟨dF.mono fun v hv => .inl (K.ne_zero _ _ hv), ⟨hN, hP⟩,
    h2.mono fun _ h => .inr (K.defined_neg_one h)⟩, fun F hF => ⟨.inl hf, ?_⟩⟩
  simpa only [neg_mul, inv_pow, inv_inv] using hD (F "I1") (by simpa only [inv_pow, inv_inv] using hF)

/-- Correctness over ℝ. -/
theorem rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionAtAnyOrder_holds_real : rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionAtAnyOrder.HoldsForAllExponents .real :=
  rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionAtAnyOrder_holds_of_laws _ _ PowerDerivativeLaws.real (InverseAndHalfIntegerPowerLaws.real .none) TrigAndExpLaws.real

/-- Correctness over ℂ. -/
theorem rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionAtAnyOrder_holds_complex : rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionAtAnyOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitutionAtAnyOrder_holds_of_laws _ _ PowerDerivativeLaws.complex (InverseAndHalfIntegerPowerLaws.complex .none) TrigAndExpLaws.complex

/-- The affine reciprocal needs only the written slope divisor. -/
def rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionAtAnyOrder : CalculusRule := { rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitution with
  id := "integration.rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionAtAnyOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:10"
  conditions := [.ne (.var "f") (.int 0)] }

private theorem rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionAtAnyOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (K : PowerDerivativeLaws I P) (J : InverseAndHalfIntegerPowerLaws I P) (C : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionAtAnyOrder.conditions rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionAtAnyOrder.body rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionAtAnyOrder.result rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionAtAnyOrder.integrals rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionAtAnyOrder.substs := by
  intro env hcs t hF
  simp [rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionAtAnyOrder, rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p at *
  obtain ⟨dF, dW⟩ := hF
  have hf : f ≠ 0 := hcs
  obtain ⟨hR, hD⟩ := affine_reciprocal_trig_substitution I P K J (T := I.cos)
    (continuous_iff_continuousAt.2 fun z => (C.cos z).continuousAt) hf dF dW.self_of_nhds
  obtain ⟨hN, hr⟩ := eventually_and.1 hR
  obtain ⟨hP, h2⟩ := eventually_and.1 hr
  refine ⟨⟨dF.mono fun v hv => .inl (K.ne_zero _ _ hv), ⟨hN, hP⟩,
    h2.mono fun _ h => .inr (K.defined_neg_one h)⟩, fun F hF => ⟨.inl hf, ?_⟩⟩
  simpa only [neg_mul, inv_pow, inv_inv] using hD (F "I1") (by simpa only [inv_pow, inv_inv] using hF)

/-- Correctness over ℝ. -/
theorem rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionAtAnyOrder_holds_real : rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionAtAnyOrder.HoldsForAllExponents .real :=
  rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionAtAnyOrder_holds_of_laws _ _ PowerDerivativeLaws.real (InverseAndHalfIntegerPowerLaws.real .none) TrigAndExpLaws.real

/-- Correctness over ℂ. -/
theorem rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionAtAnyOrder_holds_complex : rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionAtAnyOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitutionAtAnyOrder_holds_of_laws _ _ PowerDerivativeLaws.complex (InverseAndHalfIntegerPowerLaws.complex .none) TrigAndExpLaws.complex

end OSR.Rubi
