module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.QuadraticOverXParts
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules001To055
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Quadratic power over x without a factorization test -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Reduce the quadratic power by one without splitting the base. -/
def rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReductionWithUnfactoredQuadratic : CalculusRule :=
  let fm := .app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))
  let fp := .app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))
  let kernel := .app2 .mul (.pow (.app2 .root fm (.int 2)) (.int (-1)))
    (.pow (.app2 .root fp (.int 2)) (.int (-1)))
  { rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction with
    id := "integration.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReductionWithUnfactoredQuadratic"
    conditions := [.ne (.var "p") (.int 0)]
    result := quadraticOverXPartsResult .arccosh
    integrals := [("I1", .app2 .mul (quadraticWeightPower (.var "p")) kernel),
      ("I2", .app2 .mul (.app2 .mul (quadraticWeightPower (.app2 .sub (.var "p") (.int 1)))
        (affineInverseAngle .arccosh)) (.pow (.var "x") (.int (-1))))]
    description := "Reduce the quadratic power by parts without a coefficient link" }

private theorem rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReductionWithUnfactoredQuadratic_holds_of_laws [CharZero 𝕜]
    (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReductionWithUnfactoredQuadratic.conditions rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReductionWithUnfactoredQuadratic.body
      rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReductionWithUnfactoredQuadratic.result rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReductionWithUnfactoredQuadratic.integrals := by
  intro env hcs t hF
  simp [rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReductionWithUnfactoredQuadratic, rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction, quadraticOverXPartsResult, quadraticWeightPower,
    affineInverseAngle, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨⟨hQ, hA⟩, hX⟩ := hF
  have ht := K.ne_zero_of_ne_zero_or_powDefined_neg_one hX.self_of_nhds
  have hr := chc.eventually_sqrt_factors_defined_ne_zero ic hA
  have hrad₁ := hr.1.mono fun _ h => h.1
  have hrad₂ := hr.1.mono fun _ h => h.2
  have hNZ₁ := hr.2.mono fun _ h => h.1
  have hNZ₂ := hr.2.mono fun _ h => h.2
  have hdA := chc.arccosh _ hA.self_of_nhds
    (ic.radicand_ne_zero_of_root_ne_zero hrad₁.self_of_nhds hNZ₁.self_of_nhds)
  have hn₁ := hNZ₁.mono fun x h => (Or.inl h : _ ∨ P.powDefined (I.root (-1 + c * x) 2) (-1))
  have hn₂ := hNZ₂.mono fun x h => (Or.inl h : _ ∨ P.powDefined (I.root (1 + c * x) 2) (-1))
  have hshift := hQ.mono fun _ h => K.defined_sub_one h
  refine ⟨by tauto, fun F h1 h2 => ⟨by tauto, ?_⟩⟩
  have hW := ((hdA.comp t ((hasDerivAt_id' t).const_mul c)).const_mul b).const_add a
  simp only [← mul_inv_rev]
  refine quadratic_over_x_parts K hcs ht hQ.self_of_nhds ?_ h1 h2
  convert hW using 1 <;> simp only [mul_one, Function.comp_apply, mul_comm, mul_left_comm, mul_assoc]

theorem rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReductionWithUnfactoredQuadratic_holds_real :
    rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReductionWithUnfactoredQuadratic.HoldsForAllExponents .real :=
  rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReductionWithUnfactoredQuadratic_holds_of_laws PowerDerivativeLaws.real
    InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real

theorem rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReductionWithUnfactoredQuadratic_holds_complex :
    rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReductionWithUnfactoredQuadratic.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReductionWithUnfactoredQuadratic_holds_of_laws PowerDerivativeLaws.complex
    InverseFunctionDerivativeLaws.complex ArccoshDerivativeLaws.complex

end OSR.Rubi
