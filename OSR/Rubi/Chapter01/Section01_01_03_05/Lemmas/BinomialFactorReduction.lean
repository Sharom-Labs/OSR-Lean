module

public import OSR.Calculus
public import OSR.SymbolicDerivative.Laws
public import OSR.Toolkit.Statements
import Mathlib.Data.String.Basic
import OSR.FractionalPower.Semantics
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.PolynomialDerivatives

@[expose] public section
noncomputable section

/-! # Section 1.1.3.5: a reduction with a binomial factor and a linear remainder. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 600000 in
theorem Section01_01_03_05.binomial_factor_linear_remainder_reduction_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} (C : DerivativeLaws I)
    (cs : List Condition) (hs : Condition.ne (.var "b") (.int 0) ∈ cs) :
    ReductionHolds I "x" cs Toolkit.productOfBinomialPowersPAndQTimesBinomial (Toolkit.linearRemainderCombinationOfIntegrals "a" "b" "e" "f") Toolkit.integrandsOfBinomialPowersPAndPPlusOne := by
  refine two_integral_expansion_holds_of_pointwise_eq C _ (Toolkit.productOfBinomialPowersKAndQ (.var "p")) (Toolkit.productOfBinomialPowersKAndQ (Toolkit.exponentPlusOne "p"))
    (Toolkit.linearRemainderAfterDivision "a" "b" "e" "f") (Toolkit.quotientOfVariables "b" "f") (by decide) (by decide) ?_
  intro env hcs t hF
  have hb := hcs _ hs
  norm_num [Condition.Holds, Defined, eval] at hb
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [Toolkit.productOfBinomialPowersPAndQTimesBinomial, Toolkit.productOfBinomialPowersKAndQ, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [Toolkit.productOfBinomialPowersPAndQTimesBinomial, Toolkit.productOfBinomialPowersKAndQ, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hp] at h0
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [Toolkit.productOfBinomialPowersPAndQTimesBinomial, Toolkit.productOfBinomialPowersKAndQ, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hq] at h0
  norm_num [Toolkit.productOfBinomialPowersPAndQTimesBinomial, Toolkit.productOfBinomialPowersKAndQ, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hn, hp, hq] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [Toolkit.productOfBinomialPowersPAndQTimesBinomial, Toolkit.productOfBinomialPowersKAndQ, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.exponentPlusOne,
    Defined, IsDifferentiable, eval, Expr.varList, hn, hp, hq, Toolkit.toInt_add_one hp, Toolkit.toInt_neg_one, hb]
  all_goals try solve | grind -ring
  rw [Toolkit.zpow_succ_of_ne_zero _ p (by grind), Toolkit.linear_eq_remainder_add_ratio_mul_linear (env "a") _ (env "e") (env "f") (t^n) hb]
  ring

end

end OSR.Rubi
