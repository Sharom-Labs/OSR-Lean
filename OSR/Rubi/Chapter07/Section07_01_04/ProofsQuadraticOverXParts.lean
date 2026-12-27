module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.QuadraticOverXParts
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Quadratic power over x without a factorization test -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Reduce the quadratic power by one without splitting the base. -/
def rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReductionWithUnfactoredQuadratic : CalculusRule :=
  let f := .app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2))
  let kernel := .pow (.app2 .root f (.int 2)) (.int (-1))
  { rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction with
    id := "integration.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReductionWithUnfactoredQuadratic"
    conditions := [.ne (.var "p") (.int 0)]
    result := quadraticOverXPartsResult .arcsinh
    integrals := [("I1", .app2 .mul (quadraticWeightPower (.var "p")) kernel),
      ("I2", .app2 .mul (.app2 .mul (quadraticWeightPower (.app2 .sub (.var "p") (.int 1)))
        (affineInverseAngle .arcsinh)) (.pow (.var "x") (.int (-1))))]
    description := "Reduce the quadratic power by parts without a coefficient link" }

private theorem rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReductionWithUnfactoredQuadratic_holds_of_laws [CharZero 𝕜]
    (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReductionWithUnfactoredQuadratic.conditions rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReductionWithUnfactoredQuadratic.body
      rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReductionWithUnfactoredQuadratic.result rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReductionWithUnfactoredQuadratic.integrals := by
  intro env hcs t hF
  simp [rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReductionWithUnfactoredQuadratic, rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction, quadraticOverXPartsResult, quadraticWeightPower,
    affineInverseAngle, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨⟨hQ, hA⟩, hX⟩ := hF
  have ht := K.ne_zero_of_ne_zero_or_powDefined_neg_one hX.self_of_nhds
  have hr := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c * x) ^ 2) hA
    (fun x => by ring)
  have hdA := ic.hasDerivAt_arcsinh (r := 1 + (c * t) ^ 2) hA.self_of_nhds (by ring)
  have hrad := hr.1
  have hNZ := hr.2.mono fun x h => (Or.inl h : _ ∨ P.powDefined (I.root (1 + (c * x) ^ 2) 2) (-1))
  have hshift := hQ.mono fun _ h => K.defined_sub_one h
  refine ⟨by tauto, fun F h1 h2 => ⟨by tauto, ?_⟩⟩
  have hW := ((hdA.comp t ((hasDerivAt_id' t).const_mul c)).const_mul b).const_add a
  simp only [← mul_inv_rev]
  refine quadratic_over_x_parts K hcs ht hQ.self_of_nhds ?_ h1 h2
  convert hW using 1 <;> simp only [mul_one, Function.comp_apply, mul_comm, mul_left_comm, mul_assoc]

theorem rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReductionWithUnfactoredQuadratic_holds_real :
    rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReductionWithUnfactoredQuadratic.HoldsForAllExponents .real :=
  rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReductionWithUnfactoredQuadratic_holds_of_laws PowerDerivativeLaws.real
    InverseFunctionDerivativeLaws.real

theorem rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReductionWithUnfactoredQuadratic_holds_complex :
    rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReductionWithUnfactoredQuadratic.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReductionWithUnfactoredQuadratic_holds_of_laws PowerDerivativeLaws.complex
    InverseFunctionDerivativeLaws.complex

end OSR.Rubi
