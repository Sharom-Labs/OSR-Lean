module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.InverseHyperbolicUnsplitPower
public import OSR.Rubi.Chapter07.Section07_02_02.StatedRules001To007
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Substitution with an unsplit powered base -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Put the inverse coordinate inside the power before differentiating. -/
def rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower : CalculusRule :=
  { rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitution with
    id := "integration.rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower"
    conditions := [.ne (.var "b") (.int 0)]
    result := .app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1))) (.var "I1")
    integrals := [("I1", scaledHyperbolicIntegrand .cosh .sinh)]
    description := "Substitute the inverse hyperbolic coordinate without splitting the powered base" }

private theorem rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower_holds_of_laws [CharZero 𝕜]
    (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (chc : ArccoshDerivativeLaws I) (cv : ArccoshValueLaws I) (fc : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower.conditions rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower.body
      rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower.result rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower.integrals rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower.substs := by
  intro env hcs t hF
  simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower, rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitution, scaledHyperbolicIntegrand, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  obtain ⟨hM, hB, hN⟩ := hF
  have hc : c ≠ 0 := by
    rintro rfl
    exact chc.zero (by simpa using hB.self_of_nhds)
  have hr := chc.eventually_sqrt_factors_defined_ne_zero ic hB
  have hr₁ := hr.2.self_of_nhds.1
  have hr₂ := hr.2.self_of_nhds.2
  have hj := mul_ne_zero hr₁ hr₂
  have hminus := ic.radicand_ne_zero_of_root_ne_zero hr.1.self_of_nhds.1 hr₁
  have hderiv : HasDerivAt (I.fn .arccosh) _ (c * t) := chc.arccosh _ hB.self_of_nhds hminus
  rw [← mul_inv] at hderiv
  obtain ⟨hnear, hder⟩ := unscaled_hyperbolic_coordinate K (mul_ne_zero hcs hc) hj hderiv
    (fc.cosh _).continuousAt (cv.cosh_arccosh _ hB.self_of_nhds)
    (cv.sinh_arccosh _ hB.self_of_nhds) hM.self_of_nhds hN.self_of_nhds
  simp [fc.cosh_def, fc.sinh_def, hcs, hc]
  refine ⟨⟨hB, hnear.mono (fun _ h => h.1), hnear.mono (fun _ h => h.2)⟩, fun F hF => ?_⟩
  simpa only [mul_inv_rev] using hder (F "I1") hF

theorem rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower_holds_real :
    rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower.HoldsForAllExponents .real :=
  rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower_holds_of_laws PowerDerivativeLaws.real
    InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real ArccoshValueLaws.real TrigAndExpLaws.real

theorem rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower_holds_complex :
    rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower_holds_of_laws PowerDerivativeLaws.complex
    InverseFunctionDerivativeLaws.complex ArccoshDerivativeLaws.complex ArccoshValueLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
