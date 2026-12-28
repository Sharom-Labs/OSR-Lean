module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.Toolkit.LocallyConstantSquares
import OSR.Toolkit.RealPowerValues

@[expose] public section
noncomputable section

/-! # Equal-order real product rewrites -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem real_product_quotient (E : HeadInterpretation ℝ) {u v z p k : ℝ}
    (hk : (∃ j : ℤ, k = j) ∨ ¬(∃ j : ℤ, p = j))
    (h1 : (PowerExtension.realWithHeads E).powDefined u p)
    (h2 : (PowerExtension.realWithHeads E).powDefined v p)
    (h3 : (PowerExtension.realWithHeads E).powDefined z p) (e : z = u * v) :
    u ≠ 0 ∧ v ≠ 0 ∧ z ≠ 0 ∧
      (PowerExtension.realWithHeads E).powDefined u (p + -1 * k) ∧
      (PowerExtension.realWithHeads E).powDefined v (p + -1 * k) ∧
      (PowerExtension.realWithHeads E).powDefined z (p + -1 * k) ∧
      (PowerExtension.realWithHeads E).pow z (p + -1 * k) ≠ 0 ∧
      (PowerExtension.realWithHeads E).pow u (p + -1 * k) *
        (PowerExtension.realWithHeads E).pow v (p + -1 * k) *
        ((PowerExtension.realWithHeads E).pow z (p + -1 * k))⁻¹ *
        (PowerExtension.realWithHeads E).pow z p =
        (PowerExtension.realWithHeads E).pow u p * (PowerExtension.realWithHeads E).pow v p := by
  rcases hk with ⟨j, hj⟩ | hni
  · exact (InterpretationLaws.realWithHeads E).mul_pow_defined_and_eq_mul_pow hj h1 h2 h3 e
  · have hu := ((real_pow_defined_iff u p).1 h1).resolve_right (fun h => hni h.2)
    have hv := ((real_pow_defined_iff v p).1 h2).resolve_right (fun h => hni h.2)
    have hz := e.symm ▸ mul_pos hu hv
    refine ⟨hu.ne', hv.ne', hz.ne', .inl hu, .inl hv, .inl hz, (Real.rpow_pos_of_pos hz _).ne', ?_⟩
    change u ^ (p + -1 * k) * v ^ (p + -1 * k) * (z ^ (p + -1 * k))⁻¹ * z ^ p = u ^ p * v ^ p
    rw [← Real.mul_rpow hu.le hv.le, ← e, mul_inv_cancel₀ (Real.rpow_pos_of_pos hz _).ne', one_mul,
      e, Real.mul_rpow hu.le hv.le]

/-- Equal source orders force positive factors when that order is not integral. -/
def rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewritingOnSameRealPowerBranch : CalculusRule := { rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewritingOnSameRealPowerBranch"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:47"
  conditions := [.defined (.fn "k" (.args [(.var "p")])),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.nint (.var "p")),
    .eq (.var "m") (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.var "a") (.var "e"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "b") (.var "e"))) (.int 0)] }

noncomputable def rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewritingOnSameRealPowerBranch.heads : List HeadSemantics := rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting.heads

theorem rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewritingOnSameRealPowerBranch_holds_of_laws (E : HeadInterpretation ℝ) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewritingOnSameRealPowerBranch.conditions rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewritingOnSameRealPowerBranch.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
        (.app2 .mul (.var "c") (.var "e")) (.pow (.var "x") (.int 3)))), (.var "p"))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewritingOnSameRealPowerBranch.conditions F' rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewritingOnSameRealPowerBranch.result rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewritingOnSameRealPowerBranch.integrals := by
  let L := InterpretationLaws.realWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewritingOnSameRealPowerBranch] at hc hF hz ⊢
  slope_values [rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting] at hc hF hz ⊢
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    Expr.args, evalArgumentsWithPowers, evalWithPowers, and_true, true_and] at hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = K at *
  obtain ⟨hk, hK, hm, q, q2⟩ := hc
  subst hm
  obtain ⟨h1, h2⟩ := hF
  have e0 : a * d + c * e * x ^ 3 = (d + e * x) * (a + b * x + c * x ^ 2) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := real_product_quotient E (hK.imp_left And.right) h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (m + -1 * K) u0 v0 e0 (show c * e * (3 * x ^ 2) = e *
      (a + b * x + c * x ^ 2) + (d + e * x) * (b + c * (2 * x ^ 1)) by grind)
  refine ⟨by tauto, by tauto, by linear_combination l, by grind⟩

theorem rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewritingOnSameRealPowerBranch_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewritingOnSameRealPowerBranch.heads rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewritingOnSameRealPowerBranch .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewritingOnSameRealPowerBranch.heads, rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting.heads], fun E _ => rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewritingOnSameRealPowerBranch_holds_of_laws E
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewritingOnSameRealPowerBranch] at hc hx ⊢
  slope_values [rubi01_02_01_03Version4_16Rule047LinearPowerTimesLinearTimesQuadraticPowerRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "p" = p at *
  obtain ⟨-, -, hm, q, q2⟩ := hc
  obtain ⟨h1, h2⟩ := hx
  subst hm
  exact powDefined_of_eq_product_real h1 h2 (by linear_combination (-x) * q - x ^ 2 * q2)

end OSR.Rubi
