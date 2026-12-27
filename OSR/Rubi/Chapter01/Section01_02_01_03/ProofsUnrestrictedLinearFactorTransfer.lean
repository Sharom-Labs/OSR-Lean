module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules043To060WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsRules054To066OfLinearAndQuadraticPowerByReduction

/-! # Transfer a linear numerator factor without order tests. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

def linearFactorTransferConditions : List Condition := [.ne (.var "e") (.int 0)]

/-- Transfer `f + g*x` to the powers of `d + e*x`, for any exponents. -/
def rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionUnrestrictedTransfer : CalculusRule := {
  rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision with
  id := "integration.rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionUnrestrictedTransfer"
  conditions := linearFactorTransferConditions }

/-- Transfer `f + g*x` to the powers of `d + e*x`, for any exponents. -/
def rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionUnrestrictedTransfer : CalculusRule := {
  rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision with
  id := "integration.rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionUnrestrictedTransfer"
  conditions := linearFactorTransferConditions }

private theorem linear_factor_transfer_holds {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" linearFactorTransferConditions
      rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.body
      rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.result
      rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.integrals :=
  rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_of_laws
    I P L _ (by simp [linearFactorTransferConditions])

def linearFactorTransferEnv {K : Type} [Zero K] [One K] [Neg K] (key : String) : K :=
  if key = "p" then -1 else if key = "m" ∨ key = "b" then 0 else 1

/-- At `x = 0`, with unit coefficients except `b = 0`, both bases are nonzero
near the point and `m = 0`, `p = -1` falsify the former order test on `p`. -/
def LinearFactorTransferExample {K : Type} [NontriviallyNormedField K]
    (I : FieldInterpretation K) (P : PowerExtension I) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P linearFactorTransferEnv c) ∧
    ∀ᶠ x in 𝓝 (0 : K), DefinedWithPowers I P (Function.update linearFactorTransferEnv "x" x) r.body

private theorem linear_factor_transfer_example {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : PowerDerivativeLaws I P)
    {r : CalculusRule} (hc : r.conditions = linearFactorTransferConditions)
    (hb : r.body = rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.body) :
    LinearFactorTransferExample I P r := by
  unfold LinearFactorTransferExample
  rw [hc, hb]
  have hL : ∀ᶠ x in 𝓝 (0 : K), P.powDefined (1 + x) 0 := by
    have h := L.defined_affine_nhds (a := 1) (b := 1) (u := 0) (p := 0) (by simpa using L.int_defined 1 0 one_ne_zero)
    simpa using h
  have hQ : ∀ᶠ x in 𝓝 (0 : K), P.powDefined (1 + x ^ 2) (-1) := by
    have hCont : Continuous (fun x : K => 1 + x ^ 2) := continuous_const.add (continuous_id.pow 2)
    have hs : ∀ᶠ y in 𝓝 (1 + (0:K) ^ 2), P.powDefined y (-1) := by
      simpa using L.defined_intCast_nhds_of_ne_zero (u := 1) one_ne_zero (-1)
    have := (hCont.continuousAt (x := 0)).tendsto.eventually hs
    simpa using this
  refine ⟨?_, ?_⟩
  · simp [linearFactorTransferConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, linearFactorTransferEnv]
  · filter_upwards [hL,hQ] with x hx hq
    have hTwo : P.pow x 2 = x ^ 2 := by simpa using L.pow_int x 2
    simpa [rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision,
      Toolkit.linearExpression, Toolkit.powerPOfQuadraticABC, linearFactorTransferEnv,
      DefinedWithPowers, evalWithPowers, hTwo] using And.intro hx hq

theorem rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionUnrestrictedTransfer_holds_real :
    rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionUnrestrictedTransfer.HoldsForAllExponents .real :=
  linear_factor_transfer_holds PowerDerivativeLaws.real

theorem rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionUnrestrictedTransfer_holds_complex :
    rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionUnrestrictedTransfer.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  linear_factor_transfer_holds PowerDerivativeLaws.complex

theorem rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionUnrestrictedTransfer_instance :
    LinearFactorTransferExample .real .real rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionUnrestrictedTransfer ∧
    LinearFactorTransferExample .complex .complex rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionUnrestrictedTransfer :=
  ⟨linear_factor_transfer_example PowerDerivativeLaws.real rfl rfl,
    linear_factor_transfer_example PowerDerivativeLaws.complex rfl rfl⟩

theorem rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionUnrestrictedTransfer_holds_real :
    rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionUnrestrictedTransfer.HoldsForAllExponents .real :=
  linear_factor_transfer_holds PowerDerivativeLaws.real

theorem rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionUnrestrictedTransfer_holds_complex :
    rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionUnrestrictedTransfer.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  linear_factor_transfer_holds PowerDerivativeLaws.complex

theorem rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionUnrestrictedTransfer_instance :
    LinearFactorTransferExample .real .real rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionUnrestrictedTransfer ∧
    LinearFactorTransferExample .complex .complex rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionUnrestrictedTransfer :=
  ⟨linear_factor_transfer_example PowerDerivativeLaws.real rfl rfl,
    linear_factor_transfer_example PowerDerivativeLaws.complex rfl rfl⟩

end OSR.Rubi
