module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralNormalizedSquares
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Removing the cuts of factored trinomial powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The normalized linear factor powers need no slit when their order is integral. -/
def rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewritingIntegralLinearOrder : CalculusRule :=
  { rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewritingIntegralLinearOrder"
    conditions := [.int (.app2 .mul (.int 2) (.var "p")),
      .int (.fn "k" (.args [(.var "p")])),
      .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.var "b") (.int 0)]
    offCutComplex := [] }

noncomputable def rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewritingIntegralLinearOrder.heads : List HeadSemantics := rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewritingIntegralLinearOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewritingIntegralLinearOrder.heads rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewritingIntegralLinearOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewritingIntegralLinearOrder.heads, rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewritingIntegralLinearOrder] at hc hF ⊢
  slope_values [rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨ho, ⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow x (2 * n + -1) = P.pow x n * P.pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) p := by grind
  have e0 : ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) = (a) *
      ((1 + (((2 * c) * P.pow (x) (n)) * (b)⁻¹))) ^ 2 := by grind
  have hz0 := L.squared_normalization_defined_of_int ho h1 e0
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_scaled_pow_div_square_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logDeriv_of_eq_const_mul_sq (u' := ((b * (n * P.pow x (n + -1))) +
      (c * ((2 * n) * P.pow x ((2 * n) + -1))))) (w' := (((2 * c) * (n * P.pow x (n + -1))) *
      (b)⁻¹)) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow x n = y, P.pow x (n + -1) = y' at *
    clear * - q2 q3
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (I.ext.fn "u" [x]) * h5

noncomputable def halfIntegralFunctionQuadraticSample (s : String) : ℂ := if s = "b" then -4 else if s = "c" then 4 else if s = "n2" then 2 else if s = "p" then 1 / 2 else 1

theorem rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewritingIntegralLinearOrder_instance :
    IntegralCutPointInstance rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewritingIntegralLinearOrder rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting.offCutComplex.head! halfIntegralFunctionQuadraticSample 1 := by
  let power : Expr := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))
  have ha : AnalyticPowerExpression "x" power := by
    dsimp [power]
    analytic_power_expression
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewritingIntegralLinearOrder, rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting]
    norm_num [halfIntegralFunctionQuadraticSample, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · have h : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads)
        (PowerExtension.complexWithHeads reciprocalCutHeads)
        (Function.update halfIntegralFunctionQuadraticSample "x" 1) power := by
      dsimp [power]
      integral_cut_point_values [rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewritingIntegralLinearOrder, rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting]
      norm_num [halfIntegralFunctionQuadraticSample]
    filter_upwards [(ha.local_complex halfIntegralFunctionQuadraticSample 1 h).2] with a ha'
    exact ⟨by trivial, ha'⟩
  · integral_cut_point_values [rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewritingIntegralLinearOrder, rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting]
    norm_num [halfIntegralFunctionQuadraticSample]

end OSR.Rubi
