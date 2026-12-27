module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.InverseHyperbolicUnsplitPower
public import OSR.Rubi.Chapter07.Section07_01_02.StatedRules001To007
import OSR.FractionalPower.Functions
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Substitution with an unsplit powered base -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Put the inverse coordinate inside the power before differentiating. -/
def rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower : CalculusRule :=
  { rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution with
    id := "integration.rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower"
    conditions := [.ne (.app2 .mul (.var "b") (.var "c")) (.int 0)]
    result := .app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1))) (.var "I1")
    integrals := [("I1", scaledHyperbolicIntegrand .sinh .cosh)]
    description := "Substitute the inverse hyperbolic coordinate without splitting the powered base" }

private theorem rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower_holds_of_laws [CharZero 𝕜]
    (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (iv : InverseFunctionValueLaws I) (fc : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower.conditions rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower.body
      rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower.result rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower.integrals rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower.substs := by
  intro env hcs t hF
  simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower, rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution, scaledHyperbolicIntegrand, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  obtain ⟨hM, hB, hN⟩ := hF
  have hr := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c * x) ^ 2) hB
    (fun x => by ring)
  have hj := hr.2.self_of_nhds
  have hderiv := ic.hasDerivAt_arcsinh (r := 1 + (c * t) ^ 2) hB.self_of_nhds (by ring)
  obtain ⟨hnear, hder⟩ := unscaled_hyperbolic_coordinate K (mul_ne_zero hcs.1 hcs.2) hj hderiv
    (fc.sinh _).continuousAt (iv.sinh_arcsinh _ hB.self_of_nhds)
    (iv.cosh_arcsinh _ hB.self_of_nhds) hM.self_of_nhds hN.self_of_nhds
  simp [fc.sinh_def, fc.cosh_def, hcs.1, hcs.2]
  refine ⟨⟨hB, hnear.mono (fun _ h => h.1), hnear.mono (fun _ h => h.2)⟩, fun F hF => ?_⟩
  simpa only [mul_inv_rev] using hder (F "I1") hF

theorem rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower_holds_real :
    rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower.HoldsForAllExponents .real :=
  rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower_holds_of_laws PowerDerivativeLaws.real
    InverseFunctionDerivativeLaws.real InverseFunctionValueLaws.real TrigAndExpLaws.real

theorem rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower_holds_complex :
    rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower_holds_of_laws PowerDerivativeLaws.complex
    InverseFunctionDerivativeLaws.complex InverseFunctionValueLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
