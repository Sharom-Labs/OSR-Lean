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

/-! # Section 1.1.1.3: a rule for three powers that lowers the exponent of the middle one -/

namespace OSR.Rubi.Section01_01_01_03

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

set_option maxHeartbeats 600000 in
theorem middle_linear_power_lowering_holds (C : DerivativeLaws I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (cs : List Condition) (k : ℤ) (hk : 0 ≤ k) (hc : Condition.gt (.var "n") (.int k) ∈ cs)
    (hs : Condition.ne (.var "b") (.int 0) ∈ cs) :
    ReductionHolds I "x" cs (Toolkit.productOfThreeLinearPowers (.var "m") (.var "n")) (Toolkit.linearRemainderCombinationOfIntegrals "a" "b" "c" "d") Toolkit.integrandsWithMiddleLinearPowerLowered := by
  refine two_integral_expansion_holds_of_pointwise_eq C _ (Toolkit.productOfThreeLinearPowers (.var "m") (Toolkit.exponentMinusOne "n")) (Toolkit.productOfThreeLinearPowers (Toolkit.exponentPlusOne "m") (Toolkit.exponentMinusOne "n"))
    (Toolkit.linearRemainderAfterDivision "a" "b" "c" "d") (Toolkit.quotientOfVariables "b" "d") (by decide) (by decide) ?_
  intro env hcs t hF
  have hb := hcs _ hs
  norm_num [Condition.Holds, Defined, eval] at hb
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [Toolkit.productOfThreeLinearPowers, Toolkit.linearExpression, Defined, eval, hm] at h0
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [Toolkit.productOfThreeLinearPowers, Toolkit.linearExpression, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [Toolkit.productOfThreeLinearPowers, Toolkit.linearExpression, Defined, eval, hp] at h0
  have en := (I.toInt?_eq _ _).mp hn
  have pos : k < n := Toolkit.int_lt_of_interpretation_lt hlt (by simpa [Condition.Holds, Defined, eval, en] using hcs _ hc)
  norm_num [Toolkit.productOfThreeLinearPowers, Toolkit.linearExpression, Defined, eval, hm, hn, hp] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [Toolkit.productOfThreeLinearPowers, Toolkit.linearExpression, Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.exponentPlusOne, Toolkit.exponentMinusOne, Defined, IsDifferentiable, eval,
    Expr.varList, hm, hn, hp, Toolkit.toInt_add_one hm, Toolkit.toInt_sub_one hn, Toolkit.toInt_neg_one, hb]
  all_goals try solve | grind -ring
  rw [Toolkit.zpow_succ_of_ne_zero _ m h0.1.1, ← Toolkit.zpow_pred_mul_self _ n (by omega) h0.1.2]
  linear_combination (env "a" + env "b"*t)^m * (env "c" + env "d"*t)^(n + -1) *
    (env "e" + env "f"*t)^p * Toolkit.linear_eq_remainder_add_ratio_mul_linear (env "a") _ (env "c") (env "d") t hb

end

end OSR.Rubi.Section01_01_01_03
