module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules043To060WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsRules054To066OfLinearAndQuadraticPowerByReduction

@[expose] public noncomputable section

/-! # Transfer an affine weight without selecting the exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Division by the slope is necessary for this representation, but not an order test. -/
def rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionAnyOrder : CalculusRule :=
  { rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision with
    id := "integration.rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionAnyOrder"
    conditions := [.ne (.var "e") (.int 0)]
    description := "Transfer the affine weight at any defined pair of exponents when its basis has nonzero slope" }

theorem rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionAnyOrder_holds_real :
    rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionAnyOrder.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_of_laws
    FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real _ (by simp [rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionAnyOrder])

theorem rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionAnyOrder_holds_complex :
    rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionAnyOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_of_laws
    FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex _ (by simp [rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionAnyOrder])

/-- The degenerate slope still allows elimination of both affine factors. -/
def rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionConstantBasis : CalculusRule :=
  { rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision with
    id := "integration.rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionConstantBasis"
    conditions := [.eq (.var "e") (.int 0)]
    result := .app2 .mul (.pow (.var "d") (.var "m"))
      (.app2 .add (.app2 .mul (.var "f") (.var "I1")) (.app2 .mul (.var "g") (.var "I2")))
    integrals := [("I1", powerPOfQuadraticABC), ("I2", .app2 .mul (.var "x") powerPOfQuadraticABC)]
    description := "Extract the constant affine power and split the remaining affine weight" }

private theorem constant_affine_basis {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} :
    let r := rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionConstantBasis
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  intro env hc t hF
  have h0 : env "e" = 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.eq (.var "e") (.int 0)) (by simp [rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionConstantBasis])
  simp [rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionConstantBasis,
    rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision,
    linearExpression, powerPOfQuadraticABC, assignmentWithIntegralValues, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers] at hF ⊢
  simp [h0] at hF ⊢
  obtain ⟨hd, hQ⟩ := hF
  refine ⟨hQ, fun Φ h1 h2 => ⟨hd, ?_⟩⟩
  exact (((h1.const_mul (env "f")).add (h2.const_mul (env "g"))).const_mul _).congr_deriv (by ring)

theorem rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionConstantBasis_holds_real :
    rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionConstantBasis.HoldsForAllExponents .real :=
  constant_affine_basis

theorem rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionConstantBasis_holds_complex :
    rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionConstantBasis.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  constant_affine_basis

def affineWeightTransferSample (e : ℝ) (k : String) : ℝ :=
  if k = "m" then -1 else if k = "e" then e else 1

def AffineWeightTransferInstance (e : ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real (affineWeightTransferSample e) c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real (affineWeightTransferSample e) r.body

theorem rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionAnyOrder_instance :
    AffineWeightTransferInstance 1 rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionAnyOrder := by
  norm_num [AffineWeightTransferInstance, affineWeightTransferSample,
    rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionAnyOrder,
    rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision,
    linearExpression, powerPOfQuadraticABC, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Expr.closed, FieldInterpretation.real, PowerExtension.real]

theorem rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionConstantBasis_instance :
    AffineWeightTransferInstance 0 rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionConstantBasis := by
  norm_num [AffineWeightTransferInstance, affineWeightTransferSample,
    rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionConstantBasis,
    rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision,
    linearExpression, powerPOfQuadraticABC, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Expr.closed, FieldInterpretation.real, PowerExtension.real]

end OSR.Rubi
