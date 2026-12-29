module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_09.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.IntegerNewPowers
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def trinomialTwiceOrderCosecant : Expr := .app2 .mul (.int 2) (.var "p")

private def squaredBase : Expr := .app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
  (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))

/-- The residual power has integer order; the original trinomial keeps its own domain. -/
def rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewritingAtIntegralDoubleOrder : CalculusRule :=
  { rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting with
    id := "integration.rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewritingAtIntegralDoubleOrder"
    offCutComplex := []
    conditions := .int trinomialTwiceOrderCosecant :: rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting.conditions }

def rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewritingAtIntegralDoubleOrder.heads : List HeadSemantics := []

private theorem squared_trinomial_014 (E : HeadInterpretation ℂ) :
    let r := rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewritingAtIntegralDoubleOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewritingAtIntegralDoubleOrder.conditions
      rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewritingAtIntegralDoubleOrder.body rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewritingAtIntegralDoubleOrder.body [(squaredBase, trinomialTwiceOrderCosecant)] := by
    refine restrictedIntegrandHasValueAndPowers_of_integer_exponents L fun env hc t hN z hz => ?_
    obtain rfl := List.mem_singleton.1 hz
    have hF := hN.self_of_nhds
    simp only [rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewritingAtIntegralDoubleOrder, rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting, squaredBase, trinomialTwiceOrderCosecant] at hc hF ⊢
    slope_values [rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting] at hc hF ⊢
    obtain ⟨⟨k, hk⟩, horder, hdisc, hc, -, -⟩ := hc
    rw [horder] at hF
    have hCarrier := hF.2.1.1.2
    have hCarrier2 := L.pow_two_mul hCarrier
    have hu := L.pow.ne_zero _ _ hF.2.2
    refine ⟨?_, ⟨k, ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).2 hk⟩⟩
    intro hz
    apply hu
    grind
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewritingAtIntegralDoubleOrder, rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting, squaredBase, trinomialTwiceOrderCosecant] at hc hF hz ⊢
  slope_values [rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨-, q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.fnDefined .csc (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.csc L.fn hd rfl
  have hx : P.powDefined (I.fn .csc ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .csc ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .csc ((d + (e * x)))) n *
      P.pow (I.fn .csc ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n)))) p := hF.2.2
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .csc ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .csc ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .csc ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.fn .csc ((d + (e * x)))) (n + -1) *
      ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n) + -1) *
      ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .csc ((d + (e * x)))) (n + -1) *
      ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1))))) u0 w0 e0 (by
    simp only [x2]
    generalize P.pow (I.fn .csc ((d + (e * x)))) n = y, P.pow (I.fn .csc ((d + (e * x)))) (n + -1) =
      y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.fn .csc ((d + (e * x)))) (m)) * h5

/-- The new base needs no complex cut when twice the order is an integer. -/
theorem rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewritingAtIntegralDoubleOrder_holds_complex :
    rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewritingAtIntegralDoubleOrder.HoldsForAllExponentsWithHeads rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewritingAtIntegralDoubleOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => squared_trinomial_014 E⟩

end OSR.Rubi
