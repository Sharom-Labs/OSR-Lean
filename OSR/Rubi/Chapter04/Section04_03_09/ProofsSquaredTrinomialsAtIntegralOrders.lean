module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_09.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.IntegerNewPowers
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def trinomialTwiceOrderCotangent : Expr := .app2 .mul (.int 2) (.var "p")

private def squaredBase : Expr := .app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
  (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))

/-- The residual power has integer order; the original trinomial keeps its own domain. -/
def rubi04_03_09Rule004PowerOfTrinomialInCotRewritingAtIntegralDoubleOrder : CalculusRule :=
  { rubi04_03_09Rule004PowerOfTrinomialInCotRewriting with
    id := "integration.rubi04_03_09Rule004PowerOfTrinomialInCotRewritingAtIntegralDoubleOrder"
    offCutComplex := []
    conditions := .int trinomialTwiceOrderCotangent :: rubi04_03_09Rule004PowerOfTrinomialInCotRewriting.conditions }

def rubi04_03_09Rule004PowerOfTrinomialInCotRewritingAtIntegralDoubleOrder.heads : List HeadSemantics := []

private theorem squared_trinomial_004 (E : HeadInterpretation ℂ) :
    let r := rubi04_03_09Rule004PowerOfTrinomialInCotRewritingAtIntegralDoubleOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_09Rule004PowerOfTrinomialInCotRewritingAtIntegralDoubleOrder.conditions
      rubi04_03_09Rule004PowerOfTrinomialInCotRewritingAtIntegralDoubleOrder.body rubi04_03_09Rule004PowerOfTrinomialInCotRewritingAtIntegralDoubleOrder.body [(squaredBase, trinomialTwiceOrderCotangent)] := by
    refine restrictedIntegrandHasValueAndPowers_of_integer_exponents L fun env hc t hN z hz => ?_
    obtain rfl := List.mem_singleton.1 hz
    have hF := hN.self_of_nhds
    simp only [rubi04_03_09Rule004PowerOfTrinomialInCotRewritingAtIntegralDoubleOrder, rubi04_03_09Rule004PowerOfTrinomialInCotRewriting, squaredBase, trinomialTwiceOrderCotangent] at hc hF ⊢
    slope_values [rubi04_03_09Rule004PowerOfTrinomialInCotRewriting] at hc hF ⊢
    obtain ⟨⟨k, hk⟩, horder, hdisc, hc, -, -⟩ := hc
    rw [horder] at hF
    have hCarrier := hF.1.1.2
    have hCarrier2 := L.pow_two_mul hCarrier
    have hu := L.pow.ne_zero _ _ hF.2
    refine ⟨?_, ⟨k, ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).2 hk⟩⟩
    intro hz
    apply hu
    grind
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi04_03_09Rule004PowerOfTrinomialInCotRewritingAtIntegralDoubleOrder, rubi04_03_09Rule004PowerOfTrinomialInCotRewriting, squaredBase, trinomialTwiceOrderCotangent] at hc hF hz ⊢
  slope_values [rubi04_03_09Rule004PowerOfTrinomialInCotRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨-, q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.fnDefined .cot (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.cot L.fn hd rfl
  have hx : P.powDefined (I.fn .cot ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .cot ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .cot ((d + (e * x)))) n *
      P.pow (I.fn .cot ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n)))) p := hF.2
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.fn .cot ((d + (e * x)))) (n + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n) + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .cot ((d + (e * x)))) (n + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2]
    generalize P.pow (I.fn .cot ((d + (e * x)))) n = y, P.pow (I.fn .cot ((d + (e * x)))) (n + -1) =
      y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination 1 * h5

/-- The new base needs no complex cut when twice the order is an integer. -/
theorem rubi04_03_09Rule004PowerOfTrinomialInCotRewritingAtIntegralDoubleOrder_holds_complex :
    rubi04_03_09Rule004PowerOfTrinomialInCotRewritingAtIntegralDoubleOrder.HoldsForAllExponentsWithHeads rubi04_03_09Rule004PowerOfTrinomialInCotRewritingAtIntegralDoubleOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => squared_trinomial_004 E⟩

/-- The residual power has integer order; the original trinomial keeps its own domain. -/
def rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder : CalculusRule :=
  { rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting with
    id := "integration.rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder"
    offCutComplex := []
    conditions := .int trinomialTwiceOrderCotangent :: rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting.conditions }

def rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder.heads : List HeadSemantics := []

private theorem squared_trinomial_018 (E : HeadInterpretation ℂ) :
    let r := rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder.conditions
      rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder.body rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder.body [(squaredBase, trinomialTwiceOrderCotangent)] := by
    refine restrictedIntegrandHasValueAndPowers_of_integer_exponents L fun env hc t hN z hz => ?_
    obtain rfl := List.mem_singleton.1 hz
    have hF := hN.self_of_nhds
    simp only [rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder, rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting, squaredBase, trinomialTwiceOrderCotangent] at hc hF ⊢
    slope_values [rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting] at hc hF ⊢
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
  simp only [rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder, rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting, squaredBase, trinomialTwiceOrderCotangent] at hc hF hz ⊢
  slope_values [rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨-, q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.fnDefined .cot (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.cot L.fn hd rfl
  have hx : P.powDefined (I.fn .cot ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .cot ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .cot ((d + (e * x)))) n *
      P.pow (I.fn .cot ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n)))) p := hF.2.2
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.fn .cot ((d + (e * x)))) (n + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n) + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .cot ((d + (e * x)))) (n + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2]
    generalize P.pow (I.fn .cot ((d + (e * x)))) n = y, P.pow (I.fn .cot ((d + (e * x)))) (n + -1) =
      y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.fn .cot ((d + (e * x)))) (m)) * h5

/-- The new base needs no complex cut when twice the order is an integer. -/
theorem rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder_holds_complex :
    rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder.HoldsForAllExponentsWithHeads rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => squared_trinomial_018 E⟩

/-- The residual power has integer order; the original trinomial keeps its own domain. -/
def rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder : CalculusRule :=
  { rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting with
    id := "integration.rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder"
    offCutComplex := []
    conditions := .int trinomialTwiceOrderCotangent :: rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting.conditions }

def rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder.heads : List HeadSemantics := []

private theorem squared_trinomial_024 (E : HeadInterpretation ℂ) :
    let r := rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder.conditions
      rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder.body rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder.body [(squaredBase, trinomialTwiceOrderCotangent)] := by
    refine restrictedIntegrandHasValueAndPowers_of_integer_exponents L fun env hc t hN z hz => ?_
    obtain rfl := List.mem_singleton.1 hz
    have hF := hN.self_of_nhds
    simp only [rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder, rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting, squaredBase, trinomialTwiceOrderCotangent] at hc hF ⊢
    slope_values [rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting] at hc hF ⊢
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
  simp only [rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder, rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting, squaredBase, trinomialTwiceOrderCotangent] at hc hF hz ⊢
  slope_values [rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨-, q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.fnDefined .cot (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.cot L.fn hd rfl
  have hx : P.powDefined (I.fn .cot ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .cot ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .cot ((d + (e * x)))) n *
      P.pow (I.fn .cot ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n)))) p := hF.2.2
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.fn .cot ((d + (e * x)))) (n + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n) + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .cot ((d + (e * x)))) (n + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2]
    generalize P.pow (I.fn .cot ((d + (e * x)))) n = y, P.pow (I.fn .cot ((d + (e * x)))) (n + -1) =
      y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.tan ((d + (e * x)))) (m)) * h5

/-- The new base needs no complex cut when twice the order is an integer. -/
theorem rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder_holds_complex :
    rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder.HoldsForAllExponentsWithHeads rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewritingAtIntegralDoubleOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => squared_trinomial_024 E⟩

end OSR.Rubi
