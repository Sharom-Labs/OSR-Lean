module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LinearCombinationNear

@[expose] public noncomputable section

/-! # Combining two real affine powers without nonzero-order tests

The scale has to admit the written real power. The balanced product uses
positivity of its source powers rather than signs of the intercepts.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The factor rewrite on its real power domain. -/
def rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingWithDefinedScale : CalculusRule := { rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting with
  id := "integration.rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingWithDefinedScale"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:1"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "d") (.int 0),
    .or (.int (.var "m")) (.gt (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.int 0))] }

theorem rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingWithDefinedScale_holds_real :
    rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingWithDefinedScale.HoldsForAllExponents .real := by
  let L := InterpretationLawsNearPoint.real
  let I := FieldInterpretation.real
  let P := PowerExtension.real
  change ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingWithDefinedScale.conditions rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingWithDefinedScale.body rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingWithDefinedScale.result rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingWithDefinedScale.integrals
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingWithDefinedScale, rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨hbal, hd, hScale⟩ := hc
  obtain ⟨hA, hC⟩ := hF
  have hFactor : a + b * x = (b * d⁻¹) * (c + d * x) := by
    field_simp
    linear_combination -hbal
  have hScale' : (∃ k : ℤ, m = k) ∨ I.lt 0 (b * d⁻¹) := by
    simpa [I, FieldInterpretation.real, intValue?_eq_some_iff, L.pow.pow_neg_one, hd] using hScale
  have hA' : P.powDefined ((b * d⁻¹) * (c + d * x)) m := hFactor ▸ hA
  have H := L.scale _ _ _ hScale' hA'
  obtain ⟨hmn, hValue⟩ := rpow_add_of_defined H.2.1 hC
  have hAValue : P.pow (a + b * x) m = P.pow (b * d⁻¹) m * P.pow (c + d * x) m := hFactor.symm ▸ H.2.2
  have hValue' : P.pow (c + d * x) (m + n) = P.pow (c + d * x) m * P.pow (c + d * x) n := hValue
  exact ⟨hmn, ⟨hd, H.1⟩, by rw [hValue', hAValue]; ring⟩

theorem rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingWithDefinedScale_instance_real :
    let env : String → ℝ := fun k => if k = "m" then 1/3 else if k = "n" then 0 else 1
    (∀ c ∈ rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingWithDefinedScale.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingWithDefinedScale.body := by
  norm_num [rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingWithDefinedScale, rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff, PowerDerivativeLaws.real.pow_neg_one]

/-- The factor rewrite on its real power domain. -/
def rubi01_01_01_02Rule005TwoLinearPowersRewritingWithDefinedSourcePowers : CalculusRule := { rubi01_01_01_02Rule005TwoLinearPowersRewriting with
  id := "integration.rubi01_01_01_02Rule005TwoLinearPowersRewritingWithDefinedSourcePowers"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:5"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))] }

theorem rubi01_01_01_02Rule005TwoLinearPowersRewritingWithDefinedSourcePowers_holds_real :
    rubi01_01_01_02Rule005TwoLinearPowersRewritingWithDefinedSourcePowers.HoldsForAllExponents .real := by
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_01_01_02Rule005TwoLinearPowersRewritingWithDefinedSourcePowers.conditions rubi01_01_01_02Rule005TwoLinearPowersRewritingWithDefinedSourcePowers.body rubi01_01_01_02Rule005TwoLinearPowersRewritingWithDefinedSourcePowers.result rubi01_01_01_02Rule005TwoLinearPowersRewritingWithDefinedSourcePowers.integrals
  intro env hcs t hF
  simp [rubi01_01_01_02Rule005TwoLinearPowersRewritingWithDefinedSourcePowers, rubi01_01_01_02Rule005TwoLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  obtain ⟨hA, hC⟩ := hF
  have hs (x : ℝ) : a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by
    linear_combination -x * hcs
  have hp (x : ℝ) (d1 : PowerExtension.real.powDefined (a + b * x) m) (d2 : PowerExtension.real.powDefined (c + d * x) m) :
      PowerExtension.real.powDefined ((a + b * x) * (c + d * x)) m ∧
      PowerExtension.real.pow ((a + b * x) * (c + d * x)) m = PowerExtension.real.pow (a + b * x) m * PowerExtension.real.pow (c + d * x) m := by
    by_cases hm : ∃ j : ℤ, m = j
    · obtain ⟨j, rfl⟩ := hm
      simp only [PowerDerivativeLaws.real.pow_int, mul_zpow, and_true]
      exact PowerDerivativeLaws.real.int_defined _ j (mul_ne_zero (PowerDerivativeLaws.real.ne_zero _ _ d1) (PowerDerivativeLaws.real.ne_zero _ _ d2))
    · have h1 := d1.resolve_right fun H => hm H.2
      have h2 := d2.resolve_right fun H => hm H.2
      exact ⟨.inl (mul_pos h1 h2), Real.mul_rpow h1.le h2.le⟩
  simp only [PowerDerivativeLaws.real.pow_two, hs]
  refine ⟨(hA.and hC).mono fun x h => (hp x h.1 h.2).1, fun Φ h3 => ?_⟩
  rwa [(hp t hA.self_of_nhds hC.self_of_nhds).2] at h3

theorem rubi01_01_01_02Rule005TwoLinearPowersRewritingWithDefinedSourcePowers_instance_real :
    let env : String → ℝ := fun k => if k = "a" ∨ k = "c" then 0 else if k = "m" then 1/3 else 1
    (∀ c ∈ rubi01_01_01_02Rule005TwoLinearPowersRewritingWithDefinedSourcePowers.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_02Rule005TwoLinearPowersRewritingWithDefinedSourcePowers.body := by
  norm_num [rubi01_01_01_02Rule005TwoLinearPowersRewritingWithDefinedSourcePowers, rubi01_01_01_02Rule005TwoLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff, PowerDerivativeLaws.real.pow_neg_one]

end OSR.Rubi
